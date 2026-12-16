// Check the reset protocol, timing, latched answer and exact integer reference.
module height_bench;
  parameter integer K = 8;
  parameter integer B = 6;
  reg clk, reset, din;
  wire done, high;
  collatz_power dut(.clk(clk), .reset(reset), .din(din),
                    .done(done), .high(high));
  integer x, t;
  reg [2*K+8:0] expected, threshold;
  task tick;
    begin
      #1 clk = 1;
      #1 clk = 0;
    end
  endtask
  initial begin
    if (K < 1 || K > 16 || B < 1 || B > K) $fatal(1, "bad parameters");
    threshold = 1;
    for (t = 0; t < B; t = t+1) threshold = 3*threshold;
    clk = 0;
    for (x = 0; x < (1<<K); x = x+1) begin
      reset = 1;
      din = 1;
      tick();
      reset = 0;
      expected = (1<<K) + x;
      for (t = 0; t < K; t = t+1) begin
        if (done !== 1'b0) $fatal(1, "early done");
        din = x[t];
        tick();
        if (expected[0]) expected = 3*expected + 1;
        expected = expected >> 1;
      end
      repeat (3) begin
        if (done !== 1'b1 || high !== (expected >= threshold))
          $fatal(1, "wrong decision at %d", x);
        din = !din;
        tick();
      end
    end
    $display("PASS height k=%0d threshold=%0d", K, B);
    $finish;
  end
endmodule
