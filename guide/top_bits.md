# Twelve leading ones in fourteen values

[Chapter 59](../lean/book/Chapter59.html) ·
[Proof, comparisons and checks](../research_report/top_bits.md)

Take **any fourteen consecutive values of the ordinary
shortcut**. Write them in binary with units digits
aligned. At each position put a one if **any** row
has a one there. This operation is bitwise OR.

**Theorem.** The answer begins with at least twelve
ones. If the largest value has fewer than twelve bits,
the answer consists entirely of ones. There is no
restriction on the start or on where the peak occurs.

Fourteen values from 7 have maximum 26. Some of the
rows are

```text
    7   00111
   11   01011
   17   10001
   26   11010
        -----
   OR   11111
```

The other rows leave these five ones unchanged.
A short trajectory may be continued through 1 and 2.

## Where the numbers come from

To miss bit $b$ near the top, a trajectory would have
to stay at least $2^b$ while keeping bit $b$ clear.
It cannot cross the threshold in either direction
without showing the bit.

Keep the twelve positions of interest plus five
extra digits immediately below them. Even if every
lower bit is unknown, the next retained value has
at most **three** choices. Draw all the arrows.
None of the allowed starting rows has a path
lasting thirteen steps. That covers arbitrarily
large starts with a single small graph. The five
positions nearest the units digit need a short
separate check.

The compiled test is `Gap.checkedTop`, and
`Gap.top_twelve` and `Gap.leading_ones` connect
it to all exact starts. Both constants are sharp.

* Thirteen values from 164022 miss position 8,
  the twelfth position of the peak 788210.
* Fourteen values from 14563 miss position 3,
  the thirteenth position of the peak 32768.

These results concern ordinary $T$. Changing the
size of a word in an implementation plays no role
in the theorem. Compare the [full OR after a longer
wait](global_residue.md).
