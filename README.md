# Affine permutations avoiding 3412 or 4123

By Dylan Ireland, December 2026. Not peer reviewed. Corrections are welcome: please open an issue.

The paper in this repository, [paper.tex](paper.tex), proves two conjectures of the year 2010 about patterns in
periodic lists of the integers. One is by A. Crites [1]. The other one is more general and is by B. Woodhouse
and M. Zizyte [2].

The paper is on Hexagon: [hexagon:2612.07610](https://hexagonmath.org/2612.07610).

## The objects

Fix a number n, the period. An affine permutation of period n is a list of all integers, each exactly once,
without a beginning and without an end, that repeats itself every n places with all entries larger by n. For
n = 4 the entries at the places 1 to 4 can be 0, 6, 1, 3. This determines the whole list:

    ...  -4  2 -3 -1 |  0  6  1  3 |  4 10  5  7 |  8 14  9 11  ...

One more rule fixes where the list starts to count: the entries at the places 1 to n have the same sum as
1, 2, ..., n.

The pattern 3412 occurs in such a list if there are four entries, from left to right but not necessarily next
to each other, whose sizes compare like the numbers 3, 4, 1, 2. The list above contains the pattern 312 (in
the entries 6, 1, 3), but it avoids 3412.

## The question and the answer

How many affine permutations of period n avoid a given pattern? Crites showed that the number is finite
exactly if the pattern itself does not contain 321, found the numbers for all patterns of length 3 and for
most patterns of length 4, and conjectured formulas for the rest. For 3412 and for 4123 the number should be

    (1/3) * (sum over l = 0, ..., n of C(n,l)^2 C(2l,l)),

which is 1, 5, 31, 213, 1551, 11723 for n = 1, ..., 6. Woodhouse and Zizyte made a conjecture for every
pattern that arises from 1 2 3 ... k+1 by a rotation, for instance 51234, 45123, 34512 and 23451 for k = 4:
each of them should be avoided by

    (1/k) * (sum of (n! / (a_1! a_2! ... a_k!))^2 over all a_1 + ... + a_k = n)

affine permutations. For k = 3 this is the formula above.

Both conjectures are true. The sum counts the pairs of words of length n over k letters that are
rearrangements of each other. The paper translates every affine permutation into a pair of words of this kind
in which the second word ends with a fixed letter, and back. The pattern is avoided exactly if only the first
k letters of the alphabet are used.

The formula of Crites for the third pattern, 3142, was proved by N. Madras and J. Troyka [3]. So all patterns
of length 4 are now counted.

## The idea of the proof

Draw the list as points in the plane, the entry h at the place q as the point (q, h). The pattern 3412
consists of two points that go up, and two more points that go up and lie to the right of the first two and
below them. Mark all corners of the grid that have two such points on their upper left. The border of the
marked region is a periodic staircase, and a path along this border cuts the picture in two. Every point is
now joined to two steps of the path, the one in its column and the one in its row. So one has to describe
matchings between the steps of a periodic path in which not too many pairs cross each other. This can be done
by writing small numbers on the steps, with a rule that is known from the Robinson-Schensted correspondence.
The numbers on the columns form the first word, the numbers on the rows the second word.

## Check it

    python3 verify.py

This needs Python 3.8 or later and no other packages, and it takes about 20 seconds. The last line has to be
CONFIRMED. The program finds all affine permutations of small periods that avoid the patterns, straight from the
definition, for all rotations of length 2 to 6, and compares their numbers with the formula. It
translates each of them into its pair of words, checks that every pair occurs exactly once, and translates it
back.

    python3 second_check.py

This takes about 20 seconds, too. It shares no code with the first program. It goes from the words to the
affine permutations, by another method and for larger periods, and it checks the tables, the examples and the
numbers in the remarks of the paper. Both programs run on GitHub after every change.

The programs only cover small cases. That the statement holds for every period and every length rests on the
proof, which does not use them.

## Earlier work

- Crites [1] introduced the question, answered it for length 3 and for most patterns of length 4, and made the
  conjecture for 3142, 3412 and 4123.
- Woodhouse and Zizyte [2] stated the general formula, for all rotations, as a conjecture in the report on
  their summer project at the University of Washington, and checked it for small n.
- Madras and Troyka [3] proved the formula for 3142. They also made a conjecture about the growth of the
  number of bounded affine permutations that avoid a pattern. The paper shows that it is true for the
  rotations.
- For ordinary permutations J. Backelin, J. West and G. Xin [4] proved that the rotations of 1 2 ... k+1 and
  1 2 ... k+1 itself are all avoided equally often. I. Gessel [5] found their number.
- The rule for the numbers on the steps is due to S. Fomin [6]. C. Krattenthaler [7] used it for finite
  pictures of this kind.

How the work was made is stated in the Acknowledgments of the paper.

1. A. Crites, [Enumerating pattern avoidance for affine permutations](https://arxiv.org/abs/1002.1933),
   *Electronic Journal of Combinatorics* 17 (2010), R127.
2. B. Woodhouse and M. Zizyte, Enumeration of affine permutations avoiding standard permutations,
   [report](https://sites.math.washington.edu/~reu/papers/2010/milda/), University of Washington, version of
   13 August 2010, Conjecture 5.6.
3. N. Madras and J. M. Troyka, [Bounded affine permutations I. Pattern avoidance and
   enumeration](https://arxiv.org/abs/2003.00267), *Discrete Mathematics and Theoretical Computer Science* 22
   (2021), no. 2, 1.
4. J. Backelin, J. West and G. Xin, [Wilf-equivalence for singleton
   classes](https://doi.org/10.1016/j.aam.2004.11.006), *Advances in Applied Mathematics* 38 (2007), 133-148.
5. I. M. Gessel, [Symmetric functions and
   P-recursiveness](https://doi.org/10.1016/0097-3165(90)90060-A), *Journal of Combinatorial Theory, Series A*
   53 (1990), 257-285.
6. S. Fomin, [Schensted algorithms for dual graded graphs](https://doi.org/10.1023/A:1022404807578), *Journal
   of Algebraic Combinatorics* 4 (1995), 5-45.
7. C. Krattenthaler, [Growth diagrams, and increasing and decreasing chains in fillings of Ferrers
   shapes](https://arxiv.org/abs/math/0510676), *Advances in Applied Mathematics* 37 (2006), 404-431.

The paper has the full list of references.

## License and citation

Programs: MIT License. Paper and text: CC BY 4.0. See [LICENSE](LICENSE) and
[LICENSE-TEXT.md](LICENSE-TEXT.md). To cite this work, use [CITATION.cff](CITATION.cff) or the "Cite this
repository" button on GitHub.
