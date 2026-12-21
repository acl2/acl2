// Rust Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

//! Pick the declarations of the types of rustc's tree (see `src/main.rs`)
//! by the version of the compiler that builds the program, which cargo
//! names in the variable RUSTC: the configuration `rustc_1_87_0` or
//! `rustc_1_100_0`.  Also let the linker find the libraries of that
//! compiler: the library of the driver needs that of LLVM, which is in the
//! toolchain's directory `lib`.

use std::process::Command;

fn output(rustc: &str, args: &[&str]) -> String {
    let out = Command::new(rustc)
        .args(args)
        .output()
        .unwrap_or_else(|e| panic!("cannot run {rustc}: {e}"));
    String::from_utf8(out.stdout).expect("the output of rustc is UTF-8")
}

fn main() {
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    // As in "rustc 1.100.0 (0ef1bc386 2026-11-09)".
    let version = output(&rustc, &["--version"]);
    let config = match version.split_whitespace().nth(1) {
        Some("1.87.0") => "rustc_1_87_0",
        Some("1.100.0") => "rustc_1_100_0",
        _ => panic!(
            "rustc-ast-driver has declarations for rustc 1.87.0 and 1.100.0, \
             not for {}",
            version.trim()
        ),
    };
    println!("cargo:rustc-check-cfg=cfg(rustc_1_87_0)");
    println!("cargo:rustc-check-cfg=cfg(rustc_1_100_0)");
    println!("cargo:rustc-cfg={config}");
    let sysroot = output(&rustc, &["--print", "sysroot"]);
    println!("cargo:rustc-link-search=native={}/lib", sysroot.trim());
    println!("cargo:rerun-if-changed=build.rs");
}
