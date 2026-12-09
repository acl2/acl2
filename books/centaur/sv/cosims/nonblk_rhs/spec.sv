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

// The right-hand side (and any LHS select index) of a nonblocking assignment
// must be evaluated with the values from before the block's nonblocking
// updates, even when an earlier nonblocking assignment in the same block
// wrote the variable.  Blocking writes earlier in the block are still seen.

module spec (input logic [127:0] in,
             output wire [127:0] out,
             input clk);

  // Pipeline written in one block, in declaration order.
  logic [7:0] v0, v1, v2;

  // Swap or load.
  logic [7:0] s0, s1;

  // Partial writes to one variable: the second reads the old low half.
  logic [7:0] acc;

  // LHS index and RHS bit-select index read a register written earlier in
  // the block.
  logic [3:0] idx;
  logic [15:0] arr;
  logic [6:0] sel;
  logic bitsel;

  // Blocking temporary feeding a nonblocking write.
  logic [7:0] tmp, nb0, nb1;

  always @(posedge clk) begin
    v0 <= in[7:0];
    v1 <= v0;
    v2 <= v1;

    if (in[8]) begin
      s0 <= in[23:16];
      s1 <= in[31:24];
    end else begin
      s0 <= s1;
      s1 <= s0;
    end

    acc[3:0] <= in[35:32];
    acc[7:4] <= acc[3:0];

    idx <= in[43:40];
    arr[idx] <= in[44];

    sel <= in[54:48];
    bitsel <= in[sel];

    tmp = in[63:56];
    tmp = tmp + 8'd1;
    nb0 <= tmp;
    nb1 <= nb0;
  end

  assign out = { 47'b0,
                 nb1,      // 80:73
                 nb0,      // 72:65
                 bitsel,   // 64
                 arr,      // 63:48
                 acc,      // 47:40
                 s1,       // 39:32
                 s0,       // 31:24
                 v2,       // 23:16
                 v1,       // 15:8
                 v0 };     // 7:0
endmodule
