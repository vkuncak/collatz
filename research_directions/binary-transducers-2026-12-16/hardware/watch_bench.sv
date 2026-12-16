// Independent exact reference through step K, including the omitted last bit.
module watch_bench;
  parameter integer K = 8;
  parameter integer PARITIES = 0;
  reg clk, reset, din, ok;
  wire done, high;
  collatz_power dut(.clk(clk), .reset(reset), .din(din),
                    .done(done), .high(high));
  integer x, t, s;
  reg [2*K+8:0] value, p;
  task tick;
    begin
      #1 clk = 1;
      #1 clk = 0;
    end
  endtask
  initial begin
    if (K < 1 || K > 16) $fatal(1, "bad deadline");
    p = 1;
    while (3*p < (1<<K)) p = 3*p;
    s = K - (p < (1<<(K-1)));
    clk = 0;
    for (x = 0; x < (1<<K); x = x+1) begin
      reset = 1;
      din = 1;
      tick();
      reset = 0;
      value = (1<<K) + x;
      ok = 1;
      for (t = 0; t < K; t = t+1) begin
        if (t < s) begin
          if (done !== 1'b0) $fatal(1, "early done");
          din = PARITIES ? value[0] : x[t];
          tick();
        end
        if (value[0]) value = 3*value + 1;
        value = value >> 1;
        if (value < (1<<K)+x) ok = 0;
      end
      repeat (3) begin
        if (done !== 1'b1 || high !== ok)
          $fatal(1, "wrong decision at %d", x);
        din = !din;
        tick();
      end
    end
    $display("PASS survival k=%0d inputs=%0d parities=%0d", K, s, PARITIES);
    $finish;
  end
endmodule
