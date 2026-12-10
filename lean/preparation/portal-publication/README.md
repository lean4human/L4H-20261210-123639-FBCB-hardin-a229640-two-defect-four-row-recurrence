# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s empirical recurrence for four-row three-colourings with two defects (OEIS A229640)

## Original statement

    For each positive integer $n$, let $a(n)$ count the arrays with $4$ rows and $n$ columns and entries in $\{0,1,2\}$ subject to the following rules. Join $(r,c)$ in column $c$ to $(s,c+1)$ in the next column whenever both sites lie in the array and $|r-s|\le 1$. These are the horizontal bonds and the two diagonal directions. Exactly two bonds must have equal entries at their endpoints. In a row-major scan, from left to right within each row and from top to bottom across rows, an entry $b$ may occur only if every colour less than $b$ has already appeared. Does the empirical recurrence in OEIS A229640 hold for every integer $n\ge 22$, with all arithmetic in the recurrence taken over the integers?
    
    $$
    \begin{aligned}
    a(n)={}&9a(n-1) + 21a(n-2) - 270a(n-3) \\
    &- 357a(n-4) + 2967a(n-5) + 4906a(n-6) \\
    &- 10083a(n-7) - 18957a(n-8) + 15750a(n-9) \\
    &+ 31293a(n-10) - 13335a(n-11) - 23929a(n-12) \\
    &+ 6426a(n-13) + 7824a(n-14) - 1336a(n-15) \\
    &- 1152a(n-16) + 96a(n-17) + 64a(n-18)
    \end{aligned}
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences (OEIS), A229640 (2013), FORMULA. Source key hardin2013a229640.

## Definitions and assumptions

    The strip has open boundaries. The count starts at $n=1$, and the recurrence is asserted for $n\ge 22$.
