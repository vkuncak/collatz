// End-to-end Verilog test for the selected k, using bounded reference arithmetic.
module bench;
  parameter integer K = 8;
  parameter integer SLOW = 0;
  reg clk, reset, din, eof;
  wire valid, dout, done;
  collatz_power dut(.clk(clk), .reset(reset), .din(din), .eof(eof),
                    .valid(valid), .dout(dout), .done(done));
  integer x, t, cycles, written;
  reg [2*K+32:0] input_left, expected;
  task tick;
    begin
      #1 clk = 1;
      #1 clk = 0;
    end
  endtask
  initial begin
    clk = 0;
    for (x = 1; x < 1024; x = x+1) begin
      reset = 1;
      din = 0;
      eof = 0;
      tick();
      reset = 0;
      input_left = x;
      expected = x;
      for (t = 0; t < K; t = t+1)
        if (expected[0]) begin
          expected = 3*expected + 1;
          if (!SLOW) expected = expected >> 1;
        end else expected = expected >> 1;
      cycles = 0;
      written = 0;
      begin : run_word
      forever begin
        eof = (input_left == 0);
        din = eof ? 1'b1 : input_left[0]; // must be ignored after input ends
        #1;
        if (done === 1'b1) begin
          if (!eof || expected != 0 || written == 0 || valid !== 1'b0)
            $fatal(1, "premature termination at %d", x);
          disable run_word;
        end
        if (done !== 1'b0 || (valid !== 1'b0 && valid !== 1'b1))
          $fatal(1, "unknown outputs at %d", x);
        if (valid) begin
          if (expected == 0 || expected[0] !== dout)
            $fatal(1, "wrong digit at input %d, position %d", x, written);
          expected = expected >> 1;
          written = written+1;
        end
        tick();
        input_left = input_left >> 1;
        cycles = cycles+1;
        if (cycles > 3*K+20) $fatal(1, "timeout at %d", x);
      end
      end
    end
    $display("PASS k=%0d ordinary=%0d inputs=1..1023", K, SLOW);
    $finish;
  end
endmodule
