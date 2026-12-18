"""Build the annotated reading copy of the lattice cycle paper. Not for publication.

From the project root: python3 paper/annotate-lattice-cycles.py

The mathematical text of paper/lattice-cycles.tex is left untouched. This
script inserts plain-English callouts at the anchors listed below, appends a
glossary and a background reading list, and compiles the result with pdflatex
(tcolorbox required). Each anchor must match exactly one line of the source,
so the build fails loudly if the paper is restructured.
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
NAME = "lattice-cycles"
OUT = NAME + "-annotated"

PREAMBLE = r"""
% ---- additions for the annotated reading copy ----
\usepackage[most]{tcolorbox}
\definecolor{annbg}{rgb}{1.00,0.965,0.89}
\definecolor{annink}{rgb}{0.22,0.17,0.10}
\definecolor{oxide}{rgb}{0.66,0.27,0.10}
\newtcolorbox{annot}[1][In plain English]{enhanced,breakable,
  colback=annbg,colframe=annbg,boxrule=0pt,arc=0pt,outer arc=0pt,
  borderline west={2.6pt}{0pt}{oxide},
  left=10pt,right=9pt,top=6pt,bottom=6pt,before skip=8pt,after skip=8pt,
  fontupper=\sffamily\small\color{annink},
  before upper={\setlength{\parskip}{4pt}\raggedright
    {\scriptsize\bfseries\textcolor{oxide}{\MakeUppercase{#1}}}\par}}
\newcommand{\term}[1]{\textbf{#1}}
\newcommand{\gl}[2]{\par\hangindent=14pt\noindent\textbf{#1.}\enspace #2\par}
\newcommand{\rd}[3]{\par\hangindent=14pt\noindent\href{#1}{\textbf{#2}}\enspace #3\par}
\newcommand{\rdhead}[1]{\par\medskip\noindent{\normalsize\bfseries #1}\par}
% ---- end of additions ----
"""

# (anchor at the start of a source line, "before" or "after", label, body)
NOTES = [
(r"\begin{abstract}", "before", "About this annotated copy", r"""
This is a reading copy for people new to the subject. It is not the version
for publication. The paper's own text is unchanged and is set in the usual
serif type. Every shaded box in sans-serif type, like this one, is an added
explanation in everyday language.

You can read only the boxes and still follow the story. A glossary and a list
of background reading, with links, are at the end. The boxes were written by
Claude, one of the AI systems that worked on the paper, and like the paper
they have not been checked by a human expert.
"""),
(r"\begin{abstract}", "before", "The whole paper in one minute", r"""
\term{The game.} Take a list of whole numbers, for example $(2,3)$. If every
number on the list is even, halve them all. Otherwise change every number at
once: an odd number $x$ becomes $(3x+1)/2$ and an even number $x$ becomes
$3x/2$. Repeat. With a single number this is the well-known Collatz game,
with ``triple and add one'' and the halving that always follows it merged
into one step.

\term{Cycles.} Sometimes the list comes back to where it started. From
$(2,3)$ the game goes to $(3,5)$, $(5,8)$, $(8,12)$, $(4,6)$ and back to
$(2,3)$: a cycle of length 5. Two of its five lists, $(8,12)$ and $(4,6)$,
are all even, so its \term{all-even fraction} is $2/5$.

\term{Two questions.} Albertin, Bradshaw and Nguyen found all the short
cycles for lists of two numbers. They noticed that the all-even fractions
always sit close to $0.369$, and that one natural candidate, $24/65$, never
occurs. They asked: (1) can a list of any length have a cycle with fraction
exactly $24/65$? (2) For each cycle length they found, how many cycles are
there for lists of $n$ numbers?

\term{The answers.} (1) No, for lists of every length. (2) An exact formula
for each of the ten lengths, valid for every $n$. For example, for lists of
$n$ numbers there are exactly $n(n-1)/2$ cycles of length 103.

\term{How.} Short arguments turn each question into a finite search. The
searches were run by two independently written programs and repeated inside
the proof checker Lean.

\term{What it does not do.} It adds nothing to the original Collatz problem
for single numbers beyond confirming known facts about its short cycles, and
no mathematician has yet checked the proofs.
"""),
(r"\section{Introduction}", "before", "Reading the abstract", r"""
$\Z^n$ means lists of $n$ whole numbers, which may be positive, negative or
zero. $x \bmod 2$ is the remainder on dividing by 2: 0 for even numbers and
1 for odd ones, negative odd numbers included. ``Up to permutation of
coordinates'' means that $(2,3)$ and $(3,2)$ are counted as the same cycle,
since swapping the entries changes nothing about how the game runs. The
binomial coefficient $\binom nk$ is the number of ways to choose $k$ things
from $n$; for example $\binom n2=n(n-1)/2$.

Kucinski's census, from 2000, listed every cycle of length at most 400 for
lists of two numbers. The 41 and the 77 are the same set of planar cycles,
counted with and without treating $(2,3)$ and $(3,2)$ as the same.
"""),
(r"A \emph{cycle} is the orbit", "before", "The map, worked through", r"""
With one number, starting at 7: 11, 17, 26, 13, 20, 10, 5, 8, 4, 2, 1, 2,
1, \ldots{} This is the ordinary Collatz game, and it ends in the loop
$1,2,1,2$.

With two numbers the game usually runs away. From $(3,4)$ it goes to
$(5,6)$, $(8,9)$, $(12,14)$, $(6,7)$, $(9,11)$, $(14,17)$, $(21,26)$,
\ldots{} Whenever the parities are mixed the numbers are multiplied by
about $3/2$, and with two or more entries the lucky moments when everything
is even are rarer. That is why cycles are special.

Negative numbers are allowed. From $-10$ (even) the game goes to $-5$; $-5$
is odd, so it becomes $(-15+1)/2=-7$, and $-7$ becomes $(-21+1)/2=-10$.
That is a cycle of length 3.
"""),
(r"\begin{theorem}[Open Problem 1]", "before", "Why 0.369, and what a best approximation is", r"""
A step that is not all even multiplies the numbers by roughly $3/2$, and an
all-even step multiplies them by $1/2$. To return to the start, the growth
and the shrinking must cancel. If a cycle of length $L$ has $e$ all-even
steps, that requires $(3/2)^{L-e}(1/2)^{e}\approx1$, and solving gives
$e/L\approx1-\log_32=0.36907\ldots$, the number called $\alpha$ here.

$\alpha$ is not a fraction, so a cycle can only come close to it. A
\term{best approximation} is a fraction closer to $\alpha$ than any fraction
with the same or a smaller denominator. The best approximations of $\alpha$
begin $1/2$, $1/3$, $2/5$, $3/8$, $4/11$, $7/19$, $17/46$, $24/65$, $31/84$.
Every one of these except $24/65$ is the all-even fraction of some planar
cycle, which is why $24/65$ got a question of its own. The cycle of length
103, with fraction $38/103$, is the odd one out: close to $\alpha$, but not a
best approximation.
"""),
(r"In each formula the coefficient", "before", "Reading the counting table", r"""
$N_n(L)$ is the number of cycles of length $L$ for lists of $n$ numbers. The
last three columns evaluate the formula for lists of 2, 3 and 4 numbers.

Take length 5. For two numbers there is one cycle, through $(2,3)$. For three
numbers the formula $\binom32=3$ gives three: through $(0,2,3)$, $(2,2,3)$
and $(2,3,3)$. Each is the two-number cycle with a zero added or an entry
repeated. That is the general pattern. Every cycle is built from a cycle of
a few \emph{different} nonzero values by repeating values and adding zeros,
and the coefficient of $\binom nk$ counts the cycles with exactly $k$
different values. No cycle at these ten lengths uses more than five
different values, so the formulas never need $\binom n6$ or beyond.
"""),
(r"\paragraph{What is new and what is not.}", "before", "Theorem 3 in plain terms", r"""
Part 1: any cycle whose all-even fraction is at least $24/65$ has one of
four shapes, of lengths 2, 5, 8 and 46, all already known in the plane.
Part 2: a cycle with no negative entries and length below 149 has length 2,
5, 8 or 46. Both hold for lists of every length.
"""),
(r"\begin{remark}[On Proposition 8", "before", "What is new, and a small gap in the earlier paper", r"""
The individual tools are old: they come from decades of work on cycles of
the ordinary Collatz game. The new ingredients are a good choice of where to
start the clock on a cycle, and the observation that, because every entry
of the list takes the same kind of step, one search can treat lists of every
length at once.

The remark that follows concerns the earlier paper. Its computer check for
$24/65$ looked at cycles of length exactly 65. But a cycle with that
fraction could also have length 130, 195, and so on. Theorem~\ref{thm:op1} covers all of
them, so the earlier paper's statement is true.
"""),
(r"\section{Status, methods and AI assistance}", "after", "How much to trust this", r"""
A \term{computer-assisted proof} reduces a question to a finite calculation
that is too long to do by hand, then has a computer do it. Here every large
calculation was done by two programs written separately, and the results
agree.

\term{Lean} is software that checks proofs line by line. Its small trusted
core, the \term{kernel}, checks every logical step here. For the large
searches Lean instead runs compiled code and trusts the compiler, much as
one trusts a calculator. That is what \texttt{native\_decide} means.

Nobody has yet read the proofs as a referee would. Until someone does, the
results are best treated as well-checked claims.
"""),
(r"\section{Preliminaries}", "after", "Two kinds of step", r"""
An $\E$ tick is an all-even step, where everything is halved. An $\A$ tick
is any other step. The list $(2,3)$ follows $\A\A\A\E\E$ and then repeats;
that sequence of letters is its \term{word}.

$\lceil 3x/2\rceil$ means $3x/2$ rounded up, which is a compact way to write
the $\A$ rule for odd and even $x$ together. Both rules keep the order of
numbers: if one entry is smaller than another, it stays smaller. Zero stays
zero, and equal entries stay equal.
"""),
(r"\begin{lemma}[Lifting]", "before", "Only the distinct values matter", r"""
The list $(3,2,3,0)$ follows exactly the same steps as $(2,3)$: the zero is
always even, and the repeated 3 always has the same parity as the other 3.
So any list can be shrunk to its set of different nonzero values, its
\term{support}, without changing its word or its cycle length. A cycle of
supports is a \term{reduced cycle}.

Going the other way, a reduced cycle with $k$ values becomes a cycle of lists
of $n$ numbers by choosing how many copies of each value to use and how many
zeros to add. There are $\binom nk$ ways to do this, which is where the
binomial coefficients in Theorem~\ref{thm:op2} come from.
"""),
(r"\section{Open Problem 1}", "before", "Why a cycle cannot mix signs", r"""
Follow one entry $x$ once around a cycle with $a$ $\A$ ticks. In total it is
multiplied by $3^a/2^L$, plus small additions from the odd steps. Coming
back exactly to $x$ forces equation~\eqref{eq:closure}: $(2^L-3^a)\,x$ equals a sum of
terms that are never negative.

So if the halvings outweigh the triplings ($2^L>3^a$), every entry is zero or
positive, and if the triplings win ($3^a>2^L$), every entry is zero or
negative. A positive cycle therefore has all-even fraction above $\alpha$,
and a negative one below. Since $24/65=0.36923\ldots$ is above $\alpha$, a
cycle with that fraction would have to be positive.
"""),
(r"\section{Open Problem 1}", "after", "The plan", r"""
Suppose a cycle with fraction $24/65$ existed. First, Lemma~\ref{lem:phase} finds a moment
on the cycle at which the largest entry is an odd number no bigger than 1191,
and after which the largest entry can never shrink too fast. Second, a search
tree is grown from each of the 596 odd numbers up to 1191, covering lists of
every length at once. Third, the computer explores every tree to the end and
finds no such cycle.
"""),
(r"\begin{lemma}[Phase]", "before", "Choosing where to start the clock", r"""
Think of a score $H$ that takes the largest entry and corrects it for how
much it \emph{should} have grown if the cycle kept to a $24/65$ schedule.
All-even steps do not change the score, and over a full lap it can only
rise or stay level. So it has a lowest point on the cycle, and the clock is
started there.

Two things follow. The very next step must make the largest entry grow at
least as fast as the schedule, and that only happens if it is odd and at
most 1191. And the score never falls below its starting value later on,
which the search uses to cut off hopeless branches.
"""),
(r"\subsection{One search for all dimensions}", "after", "Following every candidate at once", r"""
The support of the unknown cycle at the chosen moment is some set of numbers
between 1 and $m$ that contains $m$. Trying every such set separately would
take $2^{m-1}$ attempts. Instead, the search carries all the numbers
$1,\ldots,m$ along together as \term{labels}, because every member of the
real support has to take the same sequence of steps.

At each step the search branches on $\A$ or $\E$. At an $\E$ tick every odd
label is thrown out, since an all-even step cannot involve an odd number. An
$\A$ tick needs at least one odd label to justify it, and a branch dies if
every label that justified an earlier $\A$ tick has been thrown out. The
score from Lemma~\ref{lem:phase} prunes further. A branch stops when the surviving labels
repeat values they had earlier on the same branch: from then on they go round
a cycle, whose fraction can be read off.
"""),
(r"\begin{lemma}[Termination]", "before", "Why the search must stop", r"""
If some branch went on forever, its numbers would have to grow without limit,
since otherwise values would eventually repeat. But large numbers grow by
almost exactly $3/2$ at each $\A$ tick, which is too slow to keep up with
the $24/65$ schedule, so the score test would kill the branch. K\H{o}nig's
lemma is the bookkeeping fact that a tree with at most two branches at each
point and no endless path is finite. The computer finished the search
anyway, so this lemma only explains why it could.
"""),
(r"The segments at the", "before", "What the computer found", r"""
The 596 trees have about 40 million points in all. Exactly 1,136 branches
ended in a repeat, and each repeat was one of the already known cycles, of
lengths 2, 5, 8 and 46. None had fraction $24/65$, which proves Theorem~\ref{thm:op1}.

Part 2 of Theorem~\ref{thm:gap} uses a neat fact about fractions: $31/84$ and $24/65$
are neighbours, in the sense that $24\cdot84-31\cdot65=1$, so any fraction
strictly between them has denominator at least $84+65=149$.
"""),
(r"\section{Open Problem 2}", "after", "The plan for counting", r"""
By Lemma~\ref{lem:lift} it is enough to list the reduced cycles of each length, sorted by
how many values they have; the formulas follow. In the table below, $c_k$ is
the number of reduced cycles with $k$ values. For example, at length 8 there
are 5 with two values, 11 with three, 6 with four and 1 with five. The
row ``sign'' says whether the cycles are positive or negative, and the row
``$\A$ ticks'' how many of the steps are not all even.

The single-value cycles are the familiar cycles of the ordinary Collatz
game on all integers, through $-1$, $1$, $-5$ and $-17$, together with 0.
"""),
(r"\subsection{A box for negative cycles}", "before", "Positive cycles were already found", r"""
Every positive cycle of length 2, 5, 8 or 46 passes through one of the 1,136
dead ends of the earlier search. Trying every subset of the surviving
numbers at those dead ends therefore lists all of them.
"""),
(r"\begin{lemma}[Kucinski's product bound]", "before", "A box for negative cycles", r"""
For negative cycles it is easier to work with sizes, dropping the minus
signs. Around a negative cycle the largest size cannot stay large the whole
time: large sizes are multiplied by almost exactly $3/2$ at $\A$ ticks, and
for a negative cycle that would outpace the halvings. So at some moment
every size is at most $M$. The table gives $M$ for each length. For length
84 it is 8460, far too large to try every subset directly.
"""),
(r"\emph{Lengths $3,11,19$.}", "before", "Searching backwards", r"""
For length 19 the box contains 295 numbers and so $2^{295}$ subsets, far too
many to try. Instead, for each possible word of $\A$s and $\E$s, the
program finds which numbers come back to themselves along that word, by
running the steps backwards. Only those few numbers can be in a support,
and their subsets are then tried one by one. A second program did the same
job forwards, and the two agree.
"""),
(r"\subsection{Lengths 84 and 103}", "after", "The two long lengths", r"""
First, the number of $\A$ ticks is pinned down (53 and 65) by trying every
support in two small boxes. Then the label-following search from Open
Problem 1 is adapted to negative cycles, with its own pruning rules. For
length 84 the tree has about 870 million points, which takes under two
minutes in C on four cores; for length 103 it has about 3.5 million.

The searches find exactly the six cycles that the earlier paper already
knew in the plane, each with two different values. So for lists of $n$
numbers there are $5\binom n2$ cycles of length 84 and $\binom n2$ of length
103.
"""),
(r"\section{Verification}", "after", "How it was checked", r"""
Each large search was programmed twice, once by each of the two AI systems,
and the two programs agree. For the $24/65$ search and the two long searches
they agree even on the number of points in the search tree. Lean then re-ran every search from
scratch, starting from its own definition of the map. The table lists which
program and which Lean file belong to each step.

The two Lean statements below say, in symbols, ``no cycle has fraction
$24/65$'' and ``the ten counts are exactly these''. The second is phrased so
that it rules out both missing a cycle and counting one twice.
"""),
(r"\paragraph{A direct census.}", "before", "A check that uses no theory", r"""
The census is plain brute force: start from every list in a box, run the
game, and record every cycle it reaches. It cannot prove that nothing is
missing, since a cycle is only seen if some starting list in the box reaches
it. But it found the predicted cycles, and no others.
"""),
(r"\section{Remarks and open questions}", "after", "What is still open", r"""
Cycles of other lengths may exist. A positive one would need length at least
149, and any new cycle would have an all-even fraction below $24/65$. Nobody
knows why five different values is the most any of these cycles uses. A
third question in the earlier paper, about other rules for mixed parities,
is not touched.

Most importantly, the original Collatz problem is untouched. For single
numbers these results only confirm what was already known about its short
cycles.
"""),
(r"\section*{Appendix: the reduced cycles}", "after", "How to read the appendix", r"""
Each entry is one point of a reduced cycle; apply the rule repeatedly to see
the rest. For example $\{2,3\}$ at length 5 runs $(2,3)$, $(3,5)$, $(5,8)$,
$(8,12)$, $(4,6)$, $(2,3)$, and $\{-10\}$ at length 3 runs $-10$, $-5$,
$-7$, $-10$. The length-19 entries are printed as sizes; every number in them
is negative.
"""),
]

GLOSSARY = r"""
\clearpage
\section*{Added for the reading copy: words and symbols}
{\sffamily\small\raggedright\setlength{\parskip}{3pt}\color{annink}
\gl{$\A$ tick}{A step at which not every entry is even. Odd $x$ becomes
$(3x+1)/2$ and even $x$ becomes $3x/2$.}
\gl{All-even fraction, $|\Omega_{\E}|/|\Omega|$}{The share of the points of
a cycle at which every entry is even.}
\gl{Best approximation}{A fraction closer to a given number than every
fraction with the same or a smaller denominator.}
\gl{Binomial coefficient, $\binom nk$}{The number of ways to choose $k$
things from $n$. For example $\binom42=6$.}
\gl{Box}{A range of numbers that a search must cover, such as all sizes up
to $M$.}
\gl{Ceiling and floor, $\lceil\cdot\rceil$ and $\lfloor\cdot\rfloor$}{Round
up and round down to a whole number.}
\gl{Collatz conjecture}{The claim that halving even numbers and sending odd
$x$ to $3x+1$ always leads from a positive whole number to 1. It is
unproved.}
\gl{Computer-assisted proof}{A proof that reduces a question to a finite
calculation and has a computer carry it out.}
\gl{Continued fraction}{A way of writing a number as a nested fraction. Its
truncations give the best fractions near the number.}
\gl{Coordinate, entry}{One of the numbers on a list.}
\gl{Cycle}{A list that the game brings back to itself, together with the
lists it passes through on the way.}
\gl{Dimension $n$}{The number of entries on each list.}
\gl{$\E$ tick}{A step at which every entry is even, so everything is
halved.}
\gl{Gaussian integers}{Numbers $a+bi$ with whole numbers $a$ and $b$. A pair
$(a,b)$ can be read as one of them, which is how the planar game first
arose.}
\gl{K\H{o}nig's lemma}{A tree with finitely many branches at each point and
no endless path has only finitely many points.}
\gl{Label}{A candidate number carried along by the search until it is
ruled out.}
\gl{Lean, kernel, \texttt{native\_decide}}{Lean is software that checks
proofs. The kernel is its small trusted core. \texttt{native\_decide} lets
Lean accept the result of a compiled computation, which means trusting the
compiler as well.}
\gl{Least period, length $|\Omega|$}{The number of steps a cycle takes to
come back to its start for the first time.}
\gl{Logarithm, $\log_32$}{The power to which 3 must be raised to give 2,
about $0.6309$.}
\gl{Map $C_n$}{The rule of the game for lists of $n$ numbers.}
\gl{$x\bmod2$}{The remainder on dividing $x$ by 2: 0 if $x$ is even and 1 if
it is odd.}
\gl{Negative and positive cycles}{Cycles whose entries are all zero or
negative, or all zero or positive. Lemma~\ref{lem:sign} shows every cycle is one or
the other.}
\gl{Open problem}{A question posed in print that nobody has answered yet.}
\gl{Orbit}{The sequence of lists visited from a starting list.}
\gl{Permutation}{A rearrangement of the entries of a list.}
\gl{Preprint}{A paper made public before peer review.}
\gl{Reduced cycle}{A cycle of supports, with repeated values and zeros
removed.}
\gl{Repeat leaf}{An end of a search branch where the surviving labels have
come back to values they had earlier, so they go round a cycle.}
\gl{Search tree, node, leaf}{The branching record of a search. Each point
(node) is one partial sequence of steps, and a leaf is a point where a
branch ends.}
\gl{Support}{The set of different nonzero values on a list.}
\gl{Tuple}{A list of fixed length.}
\gl{Word}{The sequence of $\A$ and $\E$ steps that an orbit follows.}
\gl{$\Z$, $\Z^n$}{All whole numbers, and all lists of $n$ whole numbers.}
\medskip
\textbf{Symbols.}\enspace
$\Omega$: a cycle.\enspace
$\Omega_{\E}$: its all-even points.\enspace
$C_n^L(z)$: the result of $L$ steps from $z$.\enspace
$\alpha=1-\log_32\approx0.36907$.\enspace
$a$: the number of $\A$ ticks in a lap; $e$: the number of $\E$ ticks.\enspace
$c_k(L)$: the number of reduced cycles of length $L$ with $k$ values.\enspace
$N_n(L)$: the number of cycles of length $L$ for lists of $n$ numbers.\enspace
$p/q$: a fraction.\enspace
$\equiv$: leaves the same remainder.\par}

\section*{Added for the reading copy: where to learn more}
{\sffamily\small\raggedright\setlength{\parskip}{4pt}\color{annink}
The titles are links. Items in each group run roughly from gentlest to most
demanding.

\rdhead{The Collatz problem}
\rd{https://www.veritasium.com/videos/2021/7/30/the-simplest-math-problem-no-one-can-solve}{The Simplest Math Problem No One Can Solve}{(Veritasium, video). The best starting point if the problem is new to you.}
\rd{https://numberphile.com/videos/uncrackable-the-collatz-conjecture}{UNCRACKABLE? The Collatz Conjecture}{(Numberphile, video). A short introduction by a mathematician.}
\rd{https://www.quantamagazine.org/mathematician-proves-huge-result-on-dangerous-problem-20191211/}{Mathematician Proves Huge Result on `Dangerous' Problem}{(Quanta Magazine). Why the problem is so hard.}
\rd{https://en.wikipedia.org/wiki/Collatz_conjecture}{Collatz conjecture}{(Wikipedia). Includes the merged ``shortcut'' step used here and the cycles on negative numbers.}
\rd{https://arxiv.org/abs/2111.02635}{The $3x+1$ Problem: An Overview}{(J.~C.~Lagarias). The standard survey, written for mathematicians.}

\rdhead{The papers this one answers}
\rd{https://www.researchgate.net/publication/391700765}{On a lattice Collatz function with nontrivial cycles}{(E.~T.~Albertin, Z.~P.~Bradshaw and A.~Nguyen). The preprint that posed the two open problems.}
\rd{https://monks.scranton.edu/files/pubs/kucinski.pdf}{Cycles for the $3x+1$ map on the Gaussian integers}{(G.~I.~Kucinski). The 2000 census of planar cycles.}
\rd{https://en.wikipedia.org/wiki/Gaussian_integer}{Gaussian integer}{(Wikipedia). The numbers $a+bi$ behind the planar game.}

\rdhead{Fractions near a number}
\rd{https://en.wikipedia.org/wiki/Continued_fraction}{Continued fraction}{(Wikipedia). How the best fractions near a number are found.}
\rd{https://en.wikipedia.org/wiki/Diophantine_approximation}{Diophantine approximation}{(Wikipedia). The theory of approximating numbers by fractions, including best approximations.}

\rdhead{Counting and searching}
\rd{https://en.wikipedia.org/wiki/Binomial_coefficient}{Binomial coefficient}{(Wikipedia). The numbers $\binom nk$ in the formulas.}
\rd{https://en.wikipedia.org/wiki/K\%C5\%91nig\%27s_lemma}{K\H{o}nig's lemma}{(Wikipedia). Why a search tree with no endless branch is finite.}

\rdhead{Computer-checked proofs}
\rd{https://en.wikipedia.org/wiki/Computer-assisted_proof}{Computer-assisted proof}{(Wikipedia). Famous examples and the debate about them.}
\rd{https://en.wikipedia.org/wiki/Lean_(proof_assistant)}{Lean (proof assistant)}{(Wikipedia). What Lean is and who uses it.}
\rd{https://lean-lang.org/learn}{Learn Lean}{(lean-lang.org). The official starting page.}
\rd{https://adam.math.hhu.de/\#/g/leanprover-community/NNG4}{Natural Number Game}{A browser game that teaches Lean by proving facts about counting numbers.}
\par}
"""

REPLACE = [
    (r"\date{Draft of 18 December 2026 (revised)}",
     r"\date{Annotated reading copy, not for publication\\"
     r"{\normalsize Draft of 18 December 2026 (revised)}}"),
    (r"\begin{document}", PREAMBLE + r"\begin{document}"),
    (r"\end{document}", GLOSSARY + r"\end{document}"),
]


def annotate(src):
    for old, new in REPLACE:
        if src.count(old) != 1:
            raise SystemExit(f"expected exactly one occurrence of {old!r}")
        src = src.replace(old, new)
    lines = src.split("\n")
    before, after = {}, {}
    for anchor, where, label, body in NOTES:
        hits = [i for i, line in enumerate(lines) if line.startswith(anchor)]
        if len(hits) != 1:
            raise SystemExit(f"anchor {anchor!r} matches {len(hits)} lines")
        box = "\\begin{annot}[%s]%s\\end{annot}" % (label, body)
        (before if where == "before" else after).setdefault(hits[0], []).append(box)
    out = []
    for i, line in enumerate(lines):
        out.extend(before.get(i, []))
        out.append(line)
        out.extend(after.get(i, []))
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--outdir", type=Path, default=ROOT / "output/pdf")
    parser.add_argument("--keep-tex", type=Path, help="also save the generated .tex here")
    args = parser.parse_args()
    tex = annotate((ROOT / "paper" / (NAME + ".tex")).read_text())
    if args.keep_tex:
        args.keep_tex.write_text(tex)
    base = ROOT / "tmp/pdfs"
    base.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=base) as tmp:
        work = Path(tmp)
        (work / (OUT + ".tex")).write_text(tex)
        for _ in range(2):
            run = subprocess.run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                                  OUT + ".tex"], cwd=work, stdout=subprocess.PIPE, text=True,
                                 errors="replace")
            if run.returncode:
                raise SystemExit(run.stdout[-3000:])
        log = (work / (OUT + ".log")).read_text(errors="replace")
        for line in log.splitlines():
            if "Overfull" in line or "Missing character:" in line or "undefined" in line:
                raise SystemExit(line)
        args.outdir.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(work / (OUT + ".pdf"), args.outdir / (OUT + ".pdf"))


if __name__ == "__main__":
    main()
