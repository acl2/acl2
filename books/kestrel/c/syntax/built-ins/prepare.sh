#!/usr/bin/env bash

# C Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Grant Jurgensen (grant@kestrel.edu)

################################################################################

# Prepare the inputs from which generate.lisp generates
# the tables of built-in functions of the GCC, Clang and CHERI dialects.
#
# For each compiler release listed below,
# and for the commit of the CHERI fork of LLVM listed below,
# this script fetches the compiler's own tables of built-in functions
# and reduces them to tab-separated text files under OUT/,
# where OUT is the "out" directory of the cache.
#
#   OUT/clang/VERSION.tsv
#     One line per Clang built-in:
#     name, type string, attribute string, header, languages,
#     target features, origin (the macro or "td"), source file.
#     The type and attribute strings use Clang's compact encoding,
#     documented in clang/include/clang/Basic/Builtins.def.
#
#   OUT/cheri/COMMIT.tsv
#     One line per built-in of the CHERI fork at the commit,
#     with the fields of OUT/clang/VERSION.tsv.
#     The type strings may also use the fork's 'm' modifier,
#     documented in the fork's clang/include/clang/Basic/Builtins.def.
#
#   OUT/gcc/VERSION/builtins.tsv
#     One line per entry of gcc/builtins.def (and the files it includes):
#     name, function type (a BT_ enumerator), BOTH_P, attributes, condition.
#   OUT/gcc/VERSION/types.tsv
#     One line per entry of gcc/builtin-types.def:
#     kind (P primitive, T pointer, F function, V variadic function),
#     enumerator, then the definition (a C expression for P;
#     the target for T; the result and parameter types for F and V).
#   OUT/gcc/VERSION/i386-builtins.tsv
#     One line per x86 built-in:
#     name, function type (a ..._FTYPE_... enumerator, or another flag),
#     origin ("def" for gcc/config/i386/i386-builtin.def,
#     "code" for a definition found in the C source code).
#   OUT/gcc/VERSION/i386-types.tsv
#     One line per entry of gcc/config/i386/i386-builtin-types.def:
#     the macro name, then its arguments.
#
#   OUT/releases.txt
#     One line per compiler release the files were prepared from:
#     compiler name (clang, gcc or cheri),
#     release tag (for cheri, the commit).
#
# Clang releases up to 18 describe their built-ins in .def files,
# which this script reads with the C preprocessor.
# Later releases describe (most of) them in TableGen .td files,
# which this script turns into .inc files with that release's clang-tblgen.
# If no installed clang-tblgen has exactly the release's version,
# this script downloads the release's sources and builds clang-tblgen,
# keeping the binary in the cache.
# The CHERI fork at the commit listed below describes its built-ins
# in .def files.
#
# Usage: prepare.sh [--cache DIR] [--jobs N] [--keep-sources]
#
#   --cache DIR     The cache directory.
#                   Default: $XDG_CACHE_HOME/acl2-c-built-ins,
#                   or ~/.cache/acl2-c-built-ins if XDG_CACHE_HOME is unset.
#   --jobs N        Parallel jobs for building clang-tblgen. Default: 8.
#   --keep-sources  Keep the LLVM source tarballs and build trees.
#
# Fetched files are not fetched again, and clang-tblgen is not built again,
# so rerunning the script after a failure resumes where it stopped.
#
# Requirements: bash, GNU sed, GNU grep, curl, tar with xz,
# a C preprocessor (cpp), and, to build clang-tblgen,
# cmake, ninja and a C++ compiler.

set -euo pipefail

################################################################################

# The compiler releases, newest last.
# Each must name a release tag of the compiler's GitHub mirror:
# llvmorg-VERSION in llvm/llvm-project, releases/gcc-VERSION in gcc-mirror/gcc.

CLANG_RELEASES=(14.0.6 15.0.7 16.0.6 17.0.6 18.1.8
                19.1.7 20.1.8 21.1.8 22.1.8 23.1.6)

GCC_RELEASES=(9.5.0 10.5.0 11.5.0 12.5.0 13.5.0 14.4.0 15.3.0 16.2.0)

# A commit of the CHERI fork of LLVM, CTSRD-CHERI/llvm-project,
# which has no release tags.

CHERI_COMMIT=dad767df52dafb49d6eb060e579226573aec177b

# The GCC files to fetch, relative to gcc/.
# Not every release has every file; missing ones are skipped.

GCC_FILES=(builtins.def builtin-types.def builtin-attrs.def
           sync-builtins.def omp-builtins.def gtm-builtins.def
           sanitizer.def coroutine-builtins.def hsa-builtins.def
           brig-builtins.def
           config/i386/i386-builtin.def config/i386/i386-builtin-types.def
           config/i386/i386-builtins.cc config/i386/i386-builtins.c
           config/i386/i386.c)

################################################################################

CACHE="${XDG_CACHE_HOME:-$HOME/.cache}/acl2-c-built-ins"
JOBS=8
KEEP_SOURCES=no

while [ $# -gt 0 ]; do
  case "$1" in
    --cache) CACHE="$2"; shift 2 ;;
    --jobs) JOBS="$2"; shift 2 ;;
    --keep-sources) KEEP_SOURCES=yes; shift ;;
    -h|--help) sed -n '/^# Prepare/,/^$/p' "$0"; exit 0 ;;
    *) echo "prepare.sh: unknown argument: $1" >&2; exit 2 ;;
  esac
done

CACHE="$(mkdir -p "$CACHE" && cd "$CACHE" && pwd)"
SRC="$CACHE/src"
BIN="$CACHE/bin"
WORK="$CACHE/work"
OUT="$CACHE/out"
mkdir -p "$SRC" "$BIN" "$WORK" "$OUT/clang" "$OUT/gcc" "$OUT/cheri"

CPP=(cpp -P -undef -nostdinc -x c)
TAB=$'\t'

log () { echo "prepare.sh: $*" >&2; }
die () { log "$*"; exit 1; }

# Download URL to FILE, unless FILE is already there.
# Fail (without leaving a partial FILE) if the URL cannot be fetched:
# with status 2 if the server reports no such file, otherwise with status 1.
fetch () {
  local url="$1" file="$2"
  [ -s "$file" ] && return 0
  mkdir -p "$(dirname "$file")"
  local code
  code="$(curl -sS -f -L --retry 3 -o "$file.part" -w '%{http_code}' "$url")" \
    || true
  if [ "$code" = 200 ]; then
    mv "$file.part" "$file"
    return 0
  fi
  rm -f "$file.part"
  [ "$code" = 404 ] && return 2
  return 1
}

# For every #include "X" in the given files that is found neither under ROOT
# nor next to the including file, create an empty X under STUB.
# These are files generated during a compiler build
# (e.g. Clang's arm_neon.inc), whose built-ins we do not read.
# Fail on an X that is absolute or has a .. component.
make_stubs () {
  local root="$1" stub="$2"; shift 2
  local f inc
  for f in "$@"; do
    { grep -h -o -E '^\s*#\s*include\s*"[^"]+"' "$f" || true; } \
      | sed -E 's/.*"([^"]+)"/\1/' \
      | while read -r inc; do
          case "$inc" in
            /* | .. | ../* | */.. | */../*)
              die "unexpected #include \"$inc\" in $f" ;;
          esac
          if [ ! -e "$root/$inc" ] && [ ! -e "$(dirname "$f")/$inc" ]; then
            mkdir -p "$(dirname "$stub/$inc")"
            : > "$stub/$inc"
          fi
        done
  done
}

# Turn the output of the C preprocessor into tab-separated lines.
# Each record starts with MARKER and has fields separated by ";;".
# The double quotes of string literals are removed,
# after joining adjacent string literals.
records_to_tsv () {
  local marker="$1"
  sed "s/$marker/\n$marker/g" \
    | { grep "^$marker" || true; } \
    | sed -E -e "s/^$marker *//" \
             -e 's/" *"//g' \
             -e 's/ *;; */\t/g' \
             -e 's/"//g' \
             -e 's/[[:space:]]+$//'
}

################################################################################
# Clang.

# Fetch the files of clang/include/clang/Basic that describe built-ins
# from the GitHub repository REPO at REF (a tag or a commit) into DIR.
fetch_clang_tables () {
  local repo="$1" ref="$2" dir="$3"
  [ -e "$dir/.complete" ] && return 0
  log "fetching the Clang tables of $repo at $ref"
  local api="https://api.github.com/repos/$repo/contents"
  local raw="https://raw.githubusercontent.com/$repo/$ref"
  local listing="$dir/listing.json"
  mkdir -p "$dir/clang/Basic"
  fetch "$api/clang/include/clang/Basic?ref=$ref" "$listing" \
    || die "cannot list clang/include/clang/Basic at $ref"
  local names
  names="$(grep -o -E '"name": *"[^"]*"' "$listing" \
             | sed -E 's/.*"([^"]*)"$/\1/' \
             | grep -E '^(Builtins.*\.(def|td)|CMakeLists\.txt)$')"
  local name
  for name in $names; do
    fetch "$raw/clang/include/clang/Basic/$name" "$dir/clang/Basic/$name" \
      || die "cannot fetch clang/include/clang/Basic/$name at $ref"
  done
  touch "$dir/.complete"
}

fetch_clang () {
  fetch_clang_tables llvm/llvm-project "llvmorg-$1" "$SRC/clang/$1"
}

fetch_cheri () {
  fetch_clang_tables CTSRD-CHERI/llvm-project "$1" "$SRC/cheri/$1"
}

# The .td files from which a build of the files fetched into ROOT
# generates built-in tables.
clang_td_files () {
  local root="$1"
  local cmake="$root/clang/Basic/CMakeLists.txt"
  [ -e "$cmake" ] || return 0
  tr '\n' ' ' < "$cmake" \
    | { grep -o -E 'clang_tablegen\([^)]*-gen-clang-builtins[^)]*\)' || true; } \
    | sed -E 's/.*SOURCE +([^ )]+).*/\1/'
}

# Print the path of a clang-tblgen whose version is exactly V,
# building one if no installed one fits.
clang_tblgen () {
  local v="$1"
  local cached="$BIN/clang-tblgen-$v"
  if [ -x "$cached" ]; then echo "$cached"; return 0; fi
  local major="${v%%.*}" candidate
  for candidate in "/usr/lib/llvm-$major/bin/clang-tblgen" \
                   "$(command -v "clang-tblgen-$major" || true)" \
                   "$(command -v clang-tblgen || true)"; do
    if [ -n "$candidate" ] && [ -x "$candidate" ] \
         && "$candidate" --version 2>/dev/null \
              | grep -q -E "version $v( |\$)"; then
      echo "$candidate"
      return 0
    fi
  done
  build_clang_tblgen "$v"
  echo "$cached"
}

build_clang_tblgen () {
  local v="$1"
  local name="llvm-project-$v.src"
  local tarball="$SRC/$name.tar.xz"
  local tree="$WORK/$name"
  local build="$WORK/build-clang-tblgen-$v"
  log "building clang-tblgen $v"
  fetch "https://github.com/llvm/llvm-project/releases/download/llvmorg-$v/$name.tar.xz" \
        "$tarball" \
    || die "cannot fetch $name.tar.xz"
  rm -rf "$tree" "$build"
  # The top-level directories that the build of clang-tblgen needs;
  # libc is needed from release 23, and absent from some earlier ones.
  local present dirs=() d
  present="$(tar -tJf "$tarball" | awk -F/ 'NF > 2 { print $2 }' | sort -u)"
  for d in llvm clang cmake third-party libc; do
    if printf '%s\n' "$present" | grep -q -x "$d"; then dirs+=("$name/$d"); fi
  done
  tar -xJf "$tarball" -C "$WORK" \
      --exclude="$name/llvm/test" --exclude="$name/llvm/unittests" \
      --exclude="$name/clang/test" --exclude="$name/clang/unittests" \
      --exclude="$name/libc/test" \
      "${dirs[@]}"
  cmake -G Ninja -S "$tree/llvm" -B "$build" \
        -DCMAKE_BUILD_TYPE=Release \
        -DCMAKE_POLICY_VERSION_MINIMUM=3.5 \
        -DLLVM_ENABLE_PROJECTS=clang \
        -DLLVM_TARGETS_TO_BUILD=X86 \
        -DLLVM_INCLUDE_TESTS=OFF \
        -DLLVM_INCLUDE_BENCHMARKS=OFF \
        -DLLVM_INCLUDE_EXAMPLES=OFF \
        -DLLVM_INCLUDE_DOCS=OFF \
        -DCLANG_INCLUDE_TESTS=OFF \
        -DCLANG_INCLUDE_DOCS=OFF \
        -DLLVM_ENABLE_ZLIB=OFF \
        -DLLVM_ENABLE_ZSTD=OFF \
        -DLLVM_ENABLE_LIBXML2=OFF \
        -DLLVM_ENABLE_TERMINFO=OFF \
        -DLLVM_ENABLE_LIBEDIT=OFF \
        > "$WORK/cmake-clang-tblgen-$v.log" 2>&1 \
    || die "cmake failed for clang-tblgen $v; see $WORK/cmake-clang-tblgen-$v.log"
  ninja -C "$build" -j "$JOBS" clang-tblgen \
        > "$WORK/ninja-clang-tblgen-$v.log" 2>&1 \
    || die "build failed for clang-tblgen $v; see $WORK/ninja-clang-tblgen-$v.log"
  cp "$build/bin/clang-tblgen" "$BIN/clang-tblgen-$v"
  if [ "$KEEP_SOURCES" = no ]; then
    rm -rf "$tree" "$build" "$tarball"
  fi
}

# The C preprocessor definitions that turn each entry of a Clang .def file
# into a record with the fields of OUT/clang/VERSION.tsv (minus the file).
# Macros that a .def file defines in terms of these (e.g. ATOMIC_BUILTIN)
# are left to its own definitions.
clang_def_prelude () {
  cat <<'EOF'
#define BUILTIN(ID, TYPE, ATTRS) \
  @@C ID ;; TYPE ;; ATTRS ;; ;; ALL_LANGUAGES ;; ;; BUILTIN
#define LIBBUILTIN(ID, TYPE, ATTRS, HEADER, LANGS) \
  @@C ID ;; TYPE ;; ATTRS ;; HEADER ;; LANGS ;; ;; LIBBUILTIN
#define LANGBUILTIN(ID, TYPE, ATTRS, LANGS) \
  @@C ID ;; TYPE ;; ATTRS ;; ;; LANGS ;; ;; LANGBUILTIN
#define TARGET_BUILTIN(ID, TYPE, ATTRS, FEATURE) \
  @@C ID ;; TYPE ;; ATTRS ;; ;; ALL_LANGUAGES ;; FEATURE ;; TARGET_BUILTIN
#define TARGET_HEADER_BUILTIN(ID, TYPE, ATTRS, HEADER, LANGS, FEATURE) \
  @@C ID ;; TYPE ;; ATTRS ;; HEADER ;; LANGS ;; FEATURE ;; TARGET_HEADER_BUILTIN
#define ATOMIC_BUILTIN(ID, TYPE, ATTRS) \
  @@C ID ;; TYPE ;; ATTRS ;; ;; ALL_LANGUAGES ;; ;; ATOMIC_BUILTIN
EOF
}

# Turn a file of entries in the format of Clang's .def files
# into lines with the fields of OUT/clang/VERSION.tsv, using WORK for scratch.
clang_def_to_tsv () {
  local file="$1" root="$2" work="$3"
  make_stubs "$root" "$work/stub" "$file"
  "${CPP[@]}" -I "$root" -I "$root/clang/Basic" -I "$work/stub" \
              -include "$work/prelude.h" "$file" \
              2> "$work/$(basename "$file").err" \
    | records_to_tsv '@@C' \
    | sed "s|\$|$TAB$(basename "$file")|" \
    || die "cpp failed on $file; see $work/$(basename "$file").err"
}

# Turn the built-in information of a .inc file generated by clang-tblgen
# into lines with the fields of OUT/clang/VERSION.tsv (minus the file).
# Entries in the "prefixed" section get PREFIX prepended to their names.
# Each entry looks like
#   Builtin::Info{Builtin::Info::StrOffsets{N /* name */, N /* type */,
#     N /* attributes */, N /* features */}, HeaderDesc::H, LANGUAGES},
# where the features may be just 0.
clang_inc_to_tsv () {
  local inc="$1" prefix="$2"
  awk -v prefix="$prefix" '
    /^#ifdef GET_BUILTIN_INFOS/          { section = "plain"; next }
    /^#ifdef GET_BUILTIN_PREFIXED_INFOS/ { section = "prefixed"; next }
    /^#endif/                            { section = ""; next }
    section != "" && /Builtin::Info\{/ {
      line = $0
      gsub(/[0-9]+ \/\* /, "", line)
      gsub(/ \*\//, "", line)
      sub(/^.*StrOffsets\{/, "", line)
      sub(/\},? *$/, "", line)
      n = split(line, f, /, /)
      name = f[1]; type = f[2]; attrs = f[3]; feature = f[4]
      sub(/\}$/, "", feature)
      if (feature == "0") feature = ""
      header = f[5]; sub(/^HeaderDesc::/, "", header)
      if (header == "NO_HEADER") header = ""
      langs = f[6]
      if (section == "prefixed") {
        if (prefix == "") {
          print "prefixed entry without a name prefix: " name > "/dev/stderr"
          exit 1
        }
        name = prefix name
      }
      print name "\t" type "\t" attrs "\t" header "\t" langs "\t" feature "\ttd"
    }' "$inc"
}

# The name prefix (e.g. __builtin_ia32_) that a .td file defines,
# either itself or in a .td file it includes, if any.
clang_td_prefix () {
  local td="$1" basic="$2"
  local files=("$td") inc
  for inc in $({ grep -o -E '^include "[^"]+"' "$td" || true; } \
                 | sed -E 's/.*"([^"]+)"/\1/'); do
    files+=("$basic/$(basename "$inc")")
  done
  local prefixes
  prefixes="$(cat "${files[@]}" 2>/dev/null \
                | { grep -o -E ': *NamePrefix<"[^"]+">' || true; } \
                | sed -E 's/.*"([^"]+)".*/\1/' | sort -u)"
  [ "$(printf '%s' "$prefixes" | grep -c '' || true)" -le 1 ] \
    || die "several name prefixes for $td: $prefixes"
  printf '%s' "$prefixes"
}

# Turn the files fetched into ROOT into OUT, using WORK for scratch.
# WHAT names the files in messages.
# V is the Clang release whose clang-tblgen reads the .td files, if any;
# if V is empty, there must be no .td files.
extract_clang_tables () {
  local what="$1" root="$2" work="$3" out="$4" v="$5"
  local basic="$root/clang/Basic"
  log "extracting $what built-ins"
  rm -rf "$work"
  mkdir -p "$work/stub"
  clang_def_prelude > "$work/prelude.h"
  local tds tblgen=""
  tds="$(clang_td_files "$root")"
  if [ -n "$tds" ]; then
    [ -n "$v" ] || die "$what describes built-ins in .td files: $tds"
    tblgen="$(clang_tblgen "$v")"
  fi
  printf '# name\ttype\tattributes\theader\tlanguages\tfeatures\torigin\tfile\n' \
    > "$out.part"
  local def
  for def in "$basic"/*.def; do
    [ -e "$def" ] || continue
    clang_def_to_tsv "$def" "$root" "$work" >> "$out.part"
  done
  # Releases 19 and 20 generate .inc files in the format of the .def files;
  # later releases generate them in the format read by clang_inc_to_tsv.
  local td
  for td in $tds; do
    local inc="$work/${td%.td}.inc"
    "$tblgen" -gen-clang-builtins -I "$root" -I "$basic" \
              "$basic/$td" -o "$inc" 2> "$inc.tblgen.err" \
      || die "clang-tblgen failed on $td; see $inc.tblgen.err"
    if grep -q '^#ifdef GET_BUILTIN_INFOS' "$inc"; then
      clang_inc_to_tsv "$inc" "$(clang_td_prefix "$basic/$td" "$basic")" \
        | sed "s|\$|$TAB$td|" \
        >> "$out.part" \
        || die "cannot read $inc"
    else
      clang_def_to_tsv "$inc" "$root" "$work" \
        | sed "s|$TAB$(basename "$inc")\$|$TAB$td|" \
        >> "$out.part"
    fi
  done
  mv "$out.part" "$out"
}

extract_clang () {
  extract_clang_tables "Clang $1" "$SRC/clang/$1" "$WORK/clang-$1" \
                       "$OUT/clang/$1.tsv" "$1"
}

extract_cheri () {
  extract_clang_tables "CHERI $1" "$SRC/cheri/$1" "$WORK/cheri-$1" \
                       "$OUT/cheri/$1.tsv" ""
}

################################################################################
# GCC.

fetch_gcc () {
  local v="$1"
  local dir="$SRC/gcc/$v"
  [ -e "$dir/.complete" ] && return 0
  log "fetching GCC $v tables"
  local raw="https://raw.githubusercontent.com/gcc-mirror/gcc/releases/gcc-$v"
  local f
  for f in "${GCC_FILES[@]}"; do
    fetch "$raw/gcc/$f" "$dir/gcc/$f" 2> /dev/null \
      || [ $? -eq 2 ] || die "cannot fetch gcc/$f of GCC $v"
  done
  [ -s "$dir/gcc/builtins.def" ] || die "cannot fetch gcc/builtins.def of GCC $v"
  touch "$dir/.complete"
}

extract_gcc () {
  local v="$1"
  local gcc="$SRC/gcc/$v/gcc"
  local i386="$gcc/config/i386"
  local work="$WORK/gcc-$v"
  local out="$OUT/gcc/$v"
  log "extracting GCC $v built-ins"
  rm -rf "$work"
  mkdir -p "$work" "$out"

  # builtins.def
  cat > "$work/builtins.c" <<'EOF'
#define DEF_BUILTIN(ENUM, NAME, CLASS, TYPE, LIBTYPE, BOTH_P, FALLBACK_P, \
                    NONANSI_P, ATTRS, IMPLICIT, COND) \
  @@G NAME ;; TYPE ;; BOTH_P ;; ATTRS ;; COND
#include "builtins.def"
EOF
  printf '# name\ttype\tboth_p\tattributes\tcondition\n' > "$out/builtins.tsv"
  "${CPP[@]}" -I "$gcc" "$work/builtins.c" \
              2> "$work/builtins.err" \
    | records_to_tsv '@@G' \
    | { grep -v '^(const char' || true; } \
    >> "$out/builtins.tsv" \
    || die "cpp failed on builtins.def of GCC $v; see $work/builtins.err"

  # builtin-types.def
  {
    local n
    for n in 0 1 2 3 4 5 6 7 8 9 10 11 12; do
      echo "#define DEF_FUNCTION_TYPE_$n(E, R, ...) @@T F ;; E ;; R ;; __VA_ARGS__"
      echo "#define DEF_FUNCTION_TYPE_VAR_$n(E, R, ...) @@T V ;; E ;; R ;; __VA_ARGS__"
    done
    echo '#define DEF_PRIMITIVE_TYPE(E, V) @@T P ;; E ;; V'
    echo '#define DEF_POINTER_TYPE(E, TT) @@T T ;; E ;; TT'
    echo '#include "builtin-types.def"'
  } > "$work/types.c"
  printf '# kind\tenumerator\tdefinition...\n' > "$out/types.tsv"
  "${CPP[@]}" -I "$gcc" "$work/types.c" 2> "$work/types.err" \
    | records_to_tsv '@@T' \
    | awk -F'\t' -v OFS='\t' '
        $1 == "F" || $1 == "V" { gsub(/ *, */, "\t", $4) } { print }' \
    >> "$out/types.tsv" \
    || die "cpp failed on builtin-types.def of GCC $v; see $work/types.err"

  # config/i386/i386-builtin-types.def
  {
    printf '# macro\targuments...\n'
    { grep -E '^DEF_[A-Z_]+ *\(' "$i386/i386-builtin-types.def" || true; } \
      | sed -E -e 's/^(DEF_[A-Z_]+) *\((.*)\)[[:space:]]*$/\1\t\2/' \
               -e 's/ *, */\t/g'
  } > "$out/i386-types.tsv"

  # config/i386/i386-builtin.def, and definitions in the C source code
  cat > "$work/i386-builtins.c" <<'EOF'
#define BDESC(...) @@X __VA_ARGS__
#define BDESC_FIRST(KIND, UPPER_KIND, ...) @@X __VA_ARGS__
#define BDESC_END(...)
#include "i386-builtin.def"
EOF
  local code=""
  local f
  for f in i386-builtins.cc i386-builtins.c i386.c; do
    if [ -s "$i386/$f" ]; then code="$i386/$f"; break; fi
  done
  printf '# name\ttype\torigin\n' > "$out/i386-builtins.tsv"
  "${CPP[@]}" -I "$i386" "$work/i386-builtins.c" \
              2> "$work/i386-builtins.err" \
    | sed 's/@@X/\n@@X/g' \
    | { grep '^@@X' || true; } \
    | awk '{
        name = ""; n = split($0, f, /,/)
        for (i = 1; i <= n; i++)
          if (match(f[i], /"[^"]*"/)) {
            name = substr(f[i], RSTART + 1, RLENGTH - 2); break }
        flag = f[n]; sub(/^ *(\(int\))? */, "", flag); sub(/ +$/, "", flag)
        if (name != "") print name "\t" flag "\tdef"
      }' \
    >> "$out/i386-builtins.tsv" \
    || die "cpp failed on i386-builtin.def of GCC $v; see $work/i386-builtins.err"
  if [ -n "$code" ]; then
    tr '\n' ' ' < "$code" \
      | { grep -o -E '(def_builtin[a-z_0-9]*|make_cpu_type_builtin) *\([^;]*"__builtin_[a-z0-9_]+"[^;]*;' || true; } \
      | sed -E 's/.*"(__builtin_[a-z0-9_]+)"([^;]*);/\1 \2/' \
      | awk '{
          type = ""
          if (match($0, /[A-Z0-9_]*_FTYPE_[A-Z0-9_]*/))
            type = substr($0, RSTART, RLENGTH)
          print $1 "\t" type "\tcode"
        }' \
      >> "$out/i386-builtins.tsv"
  fi
}

################################################################################

main () {
  local v
  for v in "${CLANG_RELEASES[@]}"; do fetch_clang "$v"; done
  fetch_cheri "$CHERI_COMMIT"
  for v in "${GCC_RELEASES[@]}"; do fetch_gcc "$v"; done
  for v in "${GCC_RELEASES[@]}"; do extract_gcc "$v"; done
  for v in "${CLANG_RELEASES[@]}"; do extract_clang "$v"; done
  extract_cheri "$CHERI_COMMIT"
  {
    for v in "${CLANG_RELEASES[@]}"; do printf 'clang\tllvmorg-%s\n' "$v"; done
    for v in "${GCC_RELEASES[@]}"; do printf 'gcc\treleases/gcc-%s\n' "$v"; done
    printf 'cheri\t%s\n' "$CHERI_COMMIT"
  } > "$OUT/releases.txt"
  log "done; output in $OUT"
}

main
