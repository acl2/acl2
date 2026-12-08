// SV - Symbolic Vector Hardware Analysis Framework
//
// License: (An MIT/X11-style license)
//
//   Permission is hereby granted, free of charge, to any person obtaining a
//   copy of this software and associated documentation files (the "Software"),
//   to deal in the Software without restriction, including without limitation
//   the rights to use, copy, modify, merge, publish, distribute, sublicense,
//   and/or sell copies of the Software, and to permit persons to whom the
//   Software is furnished to do so, subject to the following conditions:
//
//   The above copyright notice and this permission notice shall be included in
//   all copies or substantial portions of the Software.
//
//   THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
//   IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
//   FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
//   AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
//   LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
//   FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
//   DEALINGS IN THE SOFTWARE.
//
// Original author: Yahya Sohail <ysohail@tenstorrent.com>

// Sibling generate loops that each declare a localparam of the same name.
// Each loop's blocks must see their own loop's value, not the value from the
// block at the same index of an earlier loop.

module spec (input logic [127:0] in,
             output wire [127:0] out);

  // Same name, constant value, different in each loop.
  for (genvar i = 0; i < 4; i++) begin : a1
    localparam logic [7:0] P = 8'h11;
    assign out[i*8 +: 8] = in[i*8 +: 8] ^ P;
  end

  for (genvar i = 0; i < 4; i++) begin : a2
    localparam logic [7:0] P = 8'h6c;
    assign out[32 + i*8 +: 8] = in[32 + i*8 +: 8] ^ P;
  end

  // Same name, value depends on the genvar.
  for (genvar i = 0; i < 2; i++) begin : b1
    localparam int SH = 1 + i;
    assign out[64 + i*8 +: 8] = in[64 + i*8 +: 8] >> SH;
  end

  for (genvar i = 0; i < 2; i++) begin : b2
    localparam int SH = 5 + 2*i;
    assign out[80 + i*8 +: 8] = in[80 + i*8 +: 8] << SH;
  end

  // Different trip counts, and a width parameter used in a declaration.
  for (genvar i = 0; i < 3; i++) begin : c1
    localparam int W = 2;
    wire [W-1:0] w = in[96 + i*W +: W];
    assign out[96 + i*W +: W] = ~w;
  end

  for (genvar i = 0; i < 2; i++) begin : c2
    localparam int W = 5;
    wire [W-1:0] w = in[102 + i*W +: W];
    assign out[102 + i*W +: W] = w + 1;
  end

  assign out[127:112] = '0;

endmodule
