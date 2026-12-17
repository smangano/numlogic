"""Build the annotated reading copy of the ranking-coverage paper. Not for publication.

From the project root: python3 paper/annotate-ranking-coverage.py

The mathematical text of paper/ranking-coverage.tex is left untouched. This
script inserts plain-English callouts at the anchors listed below, appends a
glossary and a background reading list, and compiles the result with pdflatex
(tcolorbox required). It needs paper/coverage-words.pdf, which
paper/build-ranking-coverage.py draws. Each anchor must match exactly one
line of the source, so the build fails loudly if the paper is restructured.
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
NAME = "ranking-coverage"
OUT = NAME + "-annotated"
FIG = "coverage-words.pdf"

PREAMBLE = r"""
% ---- additions for the annotated reading copy ----
\usepackage[most]{tcolorbox}
\definecolor{annbg}{rgb}{1.00,0.965,0.89}
\definecolor{annink}{rgb}{0.22,0.17,0.10}
\newtcolorbox{annot}[1][In plain English]{enhanced,breakable,
  colback=annbg,colframe=annbg,boxrule=0pt,arc=0pt,outer arc=0pt,
  borderline west={2.6pt}{0pt}{oxide},
  left=10pt,right=9pt,top=6pt,bottom=6pt,before skip=8pt,after skip=8pt,
  fontupper=\sffamily\small\color{annink},
  before upper={\setlength{\parskip}{4pt}\raggedright
    {\scriptsize\bfseries\textcolor{oxide}{\MakeUppercase{#1}}}\par}}
\newcommand{\term}[1]{\textbf{#1}}
\newcommand{\gl}[2]{\par\hangindent=14pt\noindent\textbf{#1.}\enspace #2\par}
\newcommand{\rd}[3]{\par\hangindent=14pt\noindent\site{#1}{\textbf{#2}}\enspace #3\par}
% Sections follow one another without forced page breaks, and the notes that
% close each section sit under the text instead of at the foot of the page.
\usepackage{needspace}
\renewcommand{\pg}[3]{\par\vspace{20pt plus 6pt}\needspace{14\baselineskip}%
 \renewcommand{\sname}{#2}\pdfbookmark[1]{#1. #3}{sec#1}%
 \labeltext{#1\quad / \quad \MakeUppercase{#2}}\vspace{1pt}%
 {\LARGE\bfseries\textcolor{ink}{#3}\par}\vspace{3pt}\ruler}
\renewcommand{\bottom}[1]{\par\medskip\ruler{\small\raggedright #1\par}}
% ---- end of additions ----
"""

# (anchor at the start of a source line, "before" or "after", label, body)
NOTES = [
(r"\Hsec{Abstract}", "before", "About this annotated copy", r"""
This is a reading copy for people new to the subject. It is not the version
for publication. The paper's own text is unchanged and is set in the usual
serif type. Every shaded box in sans-serif type, like this one, is an added
explanation in everyday language.

You can read only the boxes and still follow the story. A glossary and a list
of background reading, with links, are at the end.

In the original each section fills exactly one page. The boxes change that,
so where the paper's own text says ``the next page'', read ``the next
section''.
"""),
(r"\Hsec{Abstract}", "before", "The whole paper in one minute", r"""
\term{The puzzle.} Pick any positive whole number. If it is even, halve it. If
it is odd, triple it and add one. Repeat. The \term{Collatz conjecture} says
you always end up at 1. Nobody has proved it.

\term{One way to try.} Find a way of \emph{ranking} numbers so that the
process keeps moving down the ranking and the ranking has no bottomless pits.
Something that only ever goes downhill on a hill with a bottom must stop. A
well-known refinement allows a whole \emph{team} of rankings: for any two
moments of the process, it is enough that \emph{some} member of the team says
the later number ranks lower.

\term{What this paper asks.} Suppose every ranking on the team must be
checkable by a very simple machine with a small fixed memory, which reads the
binary digits of the two numbers it compares. How many steps of the Collatz
process can such a team keep track of?

\term{What it finds.} Quite a lot, and then nothing. A team of 18 small
machines handles every pair of moments up to 232,792,559 steps apart. But for
any limit on the machines' memory there is a pair of moments, on a real
Collatz path, that \emph{every} machine within that limit fails to rank. The
later number is the earlier one with extra 1s written on the front. The
paper then measures how the reach grows with the memory allowed: exponentially
in the simplest cases, and somewhere between exponentially and
``exponentially in the square'' in general.

\term{What it does not show.} It does not prove or disprove the conjecture.
It measures the reach of one family of proof strategies.
"""),
(r"\Hsec{A finite success and its limit}", "before", "Reading the abstract", r"""
Paragraph by paragraph:

1. The Collatz rule can be carried out digit by digit by a simple circuit.
The question is how far an equally simple device can go towards \emph{proving}
that the process makes progress. A \term{comparison} is a ranking. A
\term{family} is a team of them. \term{Covering depth $r$} means the team can
rank every pair of moments at most $r$ steps apart.

2. The good news (18 machines reach 232,792,559 steps) and the bad news (some
pair always escapes). ``Bounded gaps'' means the bad depths keep coming at
regular intervals. ``Agree in every original bit'' means the later number
contains the earlier one unchanged, with extra digits on top.

3. How the reach depends on $Q$, the number of memory states each machine may
have. ``Its logarithm lies between order $Q$ and order $Q^2$'' means the reach
is at least about $2^{Q}$ and at most about $2^{Q^2}$, up to constants in the
exponent. Which of the two is right is not known.
"""),
(r"\Hsec{Guide to the paper}", "before", "The 232,792,560 example", r"""
The team of 18 only looks at how many binary digits a number has. It fails
for the first time at exactly 232,792,560 steps, on numbers that can be halved
232,792,560 times in a row. Those numbers shrink enormously, which looks like
obvious progress, yet no member of the team can say so. The team can only tell
digit counts apart up to certain remainders, and this change is invisible to
all of them at once.
"""),
(r"\pg{2}", "after", "What this section sets up", r"""
Three things are fixed here: the Collatz rule in a convenient form, what
counts as a ranking, and the kind of machine that must decide it.

$T$ is the \term{shortcut} Collatz rule. An odd step ($3x+1$) always gives an
even number, so the halving that follows is folded in. One use of $T$ is a
\term{tick}. The \term{width} $\ell(x)$ is the number of binary digits of $x$.

A \term{ranking} $R$ is a yes or no rule: $R(x,y)$ means ``$y$ ranks below
$x$''. It must be \term{transitive} (below-below is below) and have no endless
descending chains. It does not have to agree with ordinary size, and some
pairs may be left unranked.
"""),
(r"\lead{The device}", "before", "The machine", r"""
Picture a machine with two paper tapes, one for each number, written in binary
with the last digit first. It has a reading head on each tape. Each head only
moves forward, and the two can move at different speeds. The machine has a
fixed number of internal \term{states}, which is all the memory it has. It may
guess, and it says ``yes'' if some sequence of guesses ends in an accepting
state with both tapes fully read. The number of states is the machine's cost,
and the whole paper is about what a given cost can buy.
"""),
(r"\lead{Two different tests}", "before", "One ranking or a team", r"""
There are two ways to ask for progress. The first uses one ranking and asks
that each starting number sees \emph{some} drop within a deadline. The second,
the main subject here, uses a team and asks that \emph{every} pair of moments
within the deadline is ranked by some team member. The formula
$\operatorname{Cover}(\mathcal F,r)$ says exactly that: for every start $x$
and every time $t$ up to $r$, unless the path has come back to $x$, some $R$
in the team ranks $T^t x$ below $x$.
"""),
(r"\lead{Why the distinction matters}", "before", "Why a team would be enough", r"""
A theorem from the study of program termination says: if a finite team covers
\emph{all} pairs of moments, at any distance, then the process must stop. The
reason is a counting principle called Ramsey's theorem. On an endless path, one
team member would have to rank an endless sequence of moments, each below the
one before, which a ranking with no bottomless pits cannot do. So covering
every depth would prove the conjecture, up to the question of cycles. This
paper shows a fixed team of simple machines cannot even cover every depth.
"""),
(r"\pg{3}", "after", "A control experiment", r"""
Before the bad news, an example where a ranking of this kind works. $U$ is a
near-twin of the Collatz rule. Both can be computed digit by digit while
carrying a small number forward, like the carry in school addition. The two
differ in a single entry of the carry table. This section recalls, from the
author's earlier paper, that $U$ \emph{can} be ranked by a simple machine. So
the failure for Collatz is not built into the set-up.
"""),
(r"\thm{Prior result A}", "before", "What Prior result A says", r"""
For $U$ there is a machine-checkable ranking that goes down at every single
step. The best such ranking needs two infinite ladders, one stacked on top of
the other. That is the meaning of ``height $\omega+\omega$''. Here the machine
is of a more restricted kind, which reads the two numbers side by side, digit
for digit.
"""),
(r"\lead{Why a second block is necessary}", "before", "Why one ladder is not enough", r"""
Start $U$ at a number made of $n$ ones. It grows by one digit at each of its
first $n$ steps. A machine with few states cannot count that far, so it loses
track and is forced to rank arbitrarily long numbers below the early points of
the path. Those early points therefore sit above an entire infinite ladder.
"""),
(r"\pg{4}", "after", "Back to Collatz, with one ranking", r"""
This section recalls two earlier results about a \emph{single} ranking for the
real Collatz rule. A starting number \term{fails} a ranking by deadline $r$ if
none of its next $r$ iterates ranks below it, while all of them stay above
some size $B$ that we do not care about.
"""),
(r"\thm{Prior result B}", "before", "What Prior result B says", r"""
Let the deadline equal the number of digits, and count how many $n$-digit
numbers fail. For ordinary ``less than'' the count grows like
$2^{0.95\,n}$, out of $2^n$ numbers in all. The result says no side-by-side
machine ranking does better than that exponent. The constant $0.9499\ldots$
comes from a formula for counting sequences with a given share of odd steps.
"""),
(r"\thm{Prior result C}", "before", "What Prior result C says", r"""
Now allow the stronger two-speed machine of Section 2, but fix the deadline
in advance. Then, among the numbers up to $X$, almost $X$ of them fail (at
least $X^{1-\eta}$ for any small $\eta$). This rests partly on two recent
manuscripts by other authors that have not been through peer review, and the
paper uses it only as background.
"""),
(r"\pg{5}", "after", "The scoreboard", r"""
From here on the paper is about teams. $Q$ is the number of states allowed to
each machine. The question is the greatest depth a team can cover, as a
function of $Q$. Three kinds of machine are compared. They differ in what they
may look at when the two numbers have different numbers of digits:

Level 1 sees only the two digit counts. Level 2 also sees a fixed number of
digits at each end of each number. Unrestricted machines see everything.

$L_m$ is the smallest number divisible by each of $1,2,\ldots,m$. It grows
roughly like $e^m$, and it appears throughout because a machine with $m$
states can only count in cycles of length at most $m$.
"""),
(r"\thm{Theorem 1}", "before", "What Theorem 1 says", r"""
This is the main scoreboard. The first line gives a floor: with $3M$ states
per machine, even Level 1 reaches depth $L_M-1$, and more information can only
help. The second line gives ceilings for each level.

Put together: for Levels 1 and 2 the reach is exponential in $Q$, no more and
no less. For unrestricted machines the reach is at least exponential in $Q$
and at most exponential in $Q^2$. The boxed line says this in logarithms.

$\Omega$, $O$ and $\Theta$ mean ``at least about'', ``at most about'' and
``about'', ignoring constant factors.
"""),
(r"\lead{Two other budgets}", "before", "Other ways to charge", r"""
One can also limit the team to two machines, or limit the \emph{total} number
of states across the team. Both are stricter than a per-machine limit, so
their reach is no greater.
"""),
(r"\pg{6}", "after", "How the good team works", r"""
In one tick a number gains or loses at most one binary digit. So after $t$
ticks the digit count has changed by at most $t$.

If the digit count has not changed, ordinary ``less than'' or ``greater
than'' ranks the pair. Both are safe, because there are only finitely many
numbers with a given digit count.

If it has changed, compare the digit counts' remainders after division by
some modulus $m$. A machine can do this with about $3m$ states by counting
round a cycle of length $m$. The only way to fool every such machine at once
is for the digit count to change by a multiple of all the moduli.
"""),
(r"\thm{Proposition 2}", "before", "What Proposition 2 says", r"""
Use the largest power of each prime up to $M$ as moduli. Their product is
$L_M$, so the team is fooled only when the digit count changes by a multiple
of $L_M$, which cannot happen in fewer than $L_M$ ticks. At exactly $L_M$
ticks the only pairs that escape are those where the number was halved every
single time. For $M=19$ this is the team of 18 from the abstract.
"""),
(r"\pg{7}", "after", "The heart of the paper", r"""
This section and the next prove the key fact, which is about machines and
words and does not mention Collatz at all.

Take any binary word $P$ and write some 1s after it. In the paper's
last-digit-first order, that puts a run of 1s at the \emph{front} of the
number as normally written. Now make the run longer. The claim is that a
well-behaved ranking machine can never say the longer number ranks below the
shorter one, provided the run is long enough and the extra length is a
multiple of every number the machine can count to.
"""),
(r"\thm{Lemma 3}", "before", "What Lemma 3 says", r"""
A machine with $q$ states is given a number ending (in reading order) in at
least $2q^2$ ones, and the same number with $e$ more ones, where $e$ is
divisible by everything from 1 to $q$. If its ranking is transitive and has
no bottomless pits, it must answer ``no, not ranked below''.
"""),
(r"\lead{Proof}", "before", "The idea of the proof", r"""
Suppose the machine said ``yes''. A machine with $q$ states reading a long
run of identical digits must revisit a state, and the stretch between the two
visits is a \term{loop} that can be removed or repeated without changing the
answer. This is the standard ``pumping'' trick.

By removing and repeating loops the proof manufactures other pairs that the
machine must also accept. In each case they are fatal. Either the machine
ranks a number below itself, or it accepts an endless descending chain. Both
are forbidden.

The hard case is when a loop reads more digits on the second tape than on the
first. That case is finished in the next section, and it is where
transitivity is needed.
"""),
(r"\pg{8}", "after", "Finishing the proof, and the main theorem", r"""
In the hard case, the loop lets the machine step from a run of one length to
a longer run in a fixed ratio $n/m$. One step is harmless. But choosing the
starting length cleverly (the congruence) lets many steps be chained, and
transitivity turns the chain into one big jump. A jump that big forces a
second loop, one that reads only the second tape. With that loop the machine
accepts every longer run as well, and the proof can start again from there.
Repeating for ever gives an endless descending chain, which is forbidden.
"""),
(r"\thm{Theorem 4}", "before", "What Theorem 4 says", r"""
This is the main negative result. Fix the memory limit $Q$. Then at regularly
recurring depths $t$ there is a starting number $x$, as large as you like,
whose $t$-th iterate no machine within the limit ranks below $x$. Not one
machine fails. All of them fail on the same pair.

The iterate is also much larger than $x$, by a factor of at least
$2^{t/5}$. The stride $k$ only says the bad depths can be found among the
multiples of any number you choose.
"""),
(r"\lead{Two consequences}", "before", "Why this defeats every team", r"""
A team is a finite list, so its machines have some largest size $Q$. The pair
from Theorem 4 for that $Q$ escapes the whole team. It would escape even a
machine picked after seeing the pair.
"""),
(r"\pg{9}", "after", "Finding such pairs on real Collatz paths", r"""
Lemma 3 is about words. This section shows the Collatz process really
produces the required pairs: a number, and later on the same path the same
number with extra 1s on the front.

The recipe is $s$ odd steps followed by $e$ halvings. Odd steps multiply by
about $3/2$ and halvings divide by 2. If $3^s$ is just slightly larger than
$2^{s+2e}$, the arithmetic can be arranged so that the net effect is to
add $e$ ones to the front and leave every other digit alone. The formula for
$x$ does the arranging.

Powers of 3 come close to powers of 2 again and again, because $\log_2 3$ is
irrational. That is where the regularly recurring depths come from.
"""),
(r"\pg{10}", "after", "Trading machines against states", r"""
The first two paragraphs are constructions. Two machines are enough for any
depth chosen in advance, if they are allowed to be large. Many small machines
do exponentially better per state, because their moduli multiply.
"""),
(r"\Hsec{Level 1 admits an exponential upper bound}", "before", "The ceiling for Level 1", r"""
A number made only of 1s keeps growing for as many steps as it has digits.
Within $2L_Q$ steps it has gained exactly $L_Q$ digits. A Level 1 machine
sees only the digit counts, so it cannot tell this pair from two all-ones
numbers of those lengths, and Lemma 3 says it must reject those. Hence Level
1 cannot reach depth $2L_Q$.

The last paragraph shows that Level 2 really is stronger on some pairs: a
two-state machine that only looks at the last digit (odd or even) ranks a
pair that no five-state Level 1 machine can.
"""),
(r"\pg{11}", "after", "The ceiling for Level 2", r"""
A Level 2 machine also sees a few digits at each end. The proof finds a pair
on a real path whose visible ends are all 1s, so the machine still cannot tell
it from an all-ones pair, and Lemma 3 applies again.

The work is in making this true however many end digits the machine looks
at. The pair is first chosen from a table of powers of 3 that nearly match
powers of 2. Loops are then repeated to pad out the ends with as many 1s as
needed, without disturbing the rest. The padded numbers need not lie on a
Collatz path. They only have to look the same to the machine.
"""),
(r"\pg{12}", "after", "Putting a number on the ceiling", r"""
Theorem 4 says bad depths exist. This section asks how soon the first one
comes for unrestricted machines. That depends on how quickly a power of 3 can
be found that exceeds a power of 2 by a tiny margin, about one part in
$2^{2Q^2}$.

A crude argument already gives an explicit but enormous bound. The sharper
bound uses a deep published fact from number theory.
"""),
(r"\lead{A published input}", "before", "The outside ingredient", r"""
The published fact says that $\log 2/\log 3$ cannot be approximated
unusually well by fractions. In other words, a power of 2 and a power of 3
can never be too close together relative to their size. With it, the first
bad depth is at most about $2^{19Q^2}$. This is the only step in the main line
of the paper that the proof-checking software takes on trust.
"""),
(r"\pg{13}", "after", "Is the long run really needed?", r"""
Lemma 3 needs a run of about $2Q^2$ ones before it guarantees rejection. Is
that wasteful? This section says no. With a run shorter than about $Q^2/100$
there are pairs on real Collatz paths that some machine \emph{does} accept.
"""),
(r"\thm{Theorem 5}", "before", "What Theorem 5 says", r"""
$A(Q)$ is the run length beyond which rejection is guaranteed for every
machine with at most $Q$ states. The theorem pins it between $Q^2/100$ and
$2Q^2$. So the square is the true order, and any proof that only inspects
the run of 1s cannot do better.
"""),
(r"\lead{Use the lower bits as a counter}", "before", "How a machine beats a short run", r"""
The trick is to choose a pair whose digits just below the run spell out a
ruler: $n$ blocks, each $n+1$ digits long. A machine with about $9n$ states
can count the blocks and the digits within a block, and so measure a run of
length $n(n+1)$, which is far more than it could count directly. That lets it
compare the two runs exactly and rank the pair safely. The previous section's
recipe is adjusted so that such a ruler really occurs on a Collatz path.
"""),
(r"\pg{14}", "after", "Three pictures and a further experiment", r"""
The figure shows three ways the later number can extend the earlier one. In
A, extra 1s are added on top (Section 9). In B, the digits under the run act
as a ruler (Section 13). In C, extra 1s \emph{and} extra 0s are inserted in
two places.

Case C was an attempt to find a different kind of escaping pair. This section
and the next show such pairs do occur on real paths, and that they do not
help.
"""),
(r"\lead{Why the extra run does not remove the obstruction}", "before", "Why two runs are no better than one", r"""
A machine can simply ignore the top part of each number, up to and including
the inserted 0s, and then behave like a machine for the one-run case. So
anything that can be ranked in the one-run case can be ranked here too, at
about four times the cost.
"""),
(r"\pg{15}", "after", "The arithmetic behind case C", r"""
This section constructs the two-run pairs. It is checked by exact integer
arithmetic in a short program, not by the proof-checking software.

Adding 1 to every number makes the Collatz rule easier to track: an odd
step multiplies by $3/2$, and a halving step becomes ``add one, then halve''.
A chosen pattern of odd and even steps then acts on the starting number by a
single formula. The table lists, for each $Q$ from 2 to 7, a pattern that
produces the required pair. The last one takes more than three billion
steps.
"""),
(r"\pg{16}", "after", "What is and is not settled", r"""
Two different questions run through the paper, and they should not be
confused.

The \term{depth} question asks for the first pair that escapes all machines.
One escaping pair is enough.

The \term{run threshold} question asks when \emph{every} pair of a certain
shape escapes. One accepted pair is enough to show the threshold has not been
reached.

Theorem 5 settles the second question. It does not settle the first, because
the first escaping pair might be of a completely different shape.
"""),
(r"\lead{What a test on individual words can show}", "before", "A simple necessary test", r"""
If an ordinary one-tape machine with $k$ states can tell the two numbers
apart, then a two-tape ranking machine with $2k$ states can rank them. So an
escaping pair must look identical to every small one-tape machine. The pairs
built in this paper do, because their long runs of repeated digits exhaust
any small machine's ability to count.
"""),
(r"\bottom{\key{The open problem.}", "before", "The open question", r"""
Does being able to read the middle of the numbers buy more than exponential
reach? The paper does not know. Either answer would describe the power of
this one proof method and nothing more.
"""),
(r"\pg{17}", "after", "How the results were checked", r"""
\term{Lean} is software that checks a mathematical proof line by line. The
main theorems here (Lemma 3, Theorems 1, 4 and 5, Proposition 2) have been
checked by it. Three things have not: the published number-theory fact in
Section 12, the two-run construction in Sections 14 and 15, and the discussion
in Section 16. The first is taken from the literature. The second is checked
by a separate program doing exact arithmetic.

The contributions note records that two AI systems did much of the technical
work under the author's direction.
"""),
(r"\pg{18}", "after", "The sources", r"""
The nine references are of three kinds. Items 1, 2, 3, 4, 8 and 9 are
published papers or established preprints. Item 7 is the author's earlier
manuscript. Items 5 and 6 are recent manuscripts that have not been peer
reviewed, and item 6 comes from accounts run by AI agents. The main results of
Sections 5 to 16 do not depend on items 5 and 6.
"""),
]

GLOSSARY = r"""
\newpage\renewcommand{\sname}{Glossary}\pdfbookmark[1]{Glossary}{glossary}
\labeltext{ADDED FOR THE READING COPY \quad / \quad GLOSSARY}\vspace{1pt}
{\LARGE\bfseries\textcolor{ink}{Words and symbols}\par}\vspace{3pt}\ruler
{\sffamily\small\raggedright\setlength{\parskip}{3pt}\color{annink}
\gl{Accept}{What a machine does when it answers ``yes''.}
\gl{Aligned}{Said of an extension whose extra length is a multiple of every
number up to the state budget, so that no small machine can detect it by
counting in cycles.}
\gl{Binary, bit}{Writing numbers with the digits 0 and 1. A bit is one such
digit. The \emph{low} bits are the last digits and the \emph{high} bits the
first.}
\gl{Bounded gaps}{Occurring again and again, with never more than a fixed
distance between one occurrence and the next.}
\gl{Budget $Q$}{The largest number of states a machine is allowed.}
\gl{Canonical word}{The binary form of a number with no unnecessary zeros in
front.}
\gl{Carry}{A small number passed along from one digit to the next during
arithmetic, as in school addition.}
\gl{Chain}{A sequence in which each item ranks below the one before.}
\gl{Collatz conjecture}{The claim that halving even numbers and sending odd
$x$ to $3x+1$ always leads to 1.}
\gl{Comparison, ranking, $R(x,y)$}{A yes or no rule saying whether $y$ ranks
below $x$. In this paper it must be transitive and well-founded.}
\gl{Congruence, $a\equiv b \pmod m$}{$a$ and $b$ leave the same remainder
when divided by $m$.}
\gl{Coprime}{Having no common factor other than 1.}
\gl{Cover, coverage depth}{A family covers depth $r$ if every pair of moments
at most $r$ ticks apart on any path is ranked by some member. The coverage
depth is the greatest such $r$.}
\gl{Cutoff $B$}{A size below which we do not care what happens.}
\gl{Deterministic}{Describes a machine that never guesses.}
\gl{Diophantine estimate}{A statement about how closely fractions can
approximate a given number.}
\gl{Eligible reader}{A machine within the state budget whose comparison is
transitive and well-founded.}
\gl{Family}{A finite team of comparisons. Any one member may be used for a
given pair.}
\gl{Final state}{A state in which the machine answers ``yes'' if it has
finished reading.}
\gl{Finite-state}{Having a fixed, finite amount of memory.}
\gl{Head}{The part of a machine that reads one tape. \emph{Independent} heads
may move at different speeds.}
\gl{Height, ordinal height}{A measure of how tall a well-founded ranking is.
It can exceed every counting number.}
\gl{Irrational rotation}{Repeatedly stepping round a circle by a fixed
irrational fraction of a turn. Every arc is visited again and again.}
\gl{Iterate, $T^t x$}{The number reached from $x$ after $t$ ticks.}
\gl{Lean, Mathlib}{Lean is software that checks mathematical proofs. Mathlib
is its community library of already checked mathematics.}
\gl{Least common multiple, $L_m$}{The smallest number divisible by each of
$1,\ldots,m$. For example $L_{19}=232{,}792{,}560$.}
\gl{Level 1, Level 2}{Machines that, for numbers of different widths, see
only the widths (Level 1) or the widths and a fixed number of digits at each
end (Level 2).}
\gl{Loop, pumping}{A machine reading a long enough input must revisit a
state. The stretch between the two visits is a loop. It can be removed or
repeated without changing the answer. Doing so is called pumping.}
\gl{Miss}{A pair of moments that no member of the family ranks.}
\gl{Modulus, residue}{Dividing by the modulus $m$ leaves a remainder, also
called a residue. $a \bmod m$ is that remainder.}
\gl{Nondeterministic}{Describes a machine that is allowed to guess. It
accepts if some sequence of guesses works.}
\gl{Orbit, path}{The sequence of numbers visited from a starting number.}
\gl{Ordinal, $\omega$}{Ordinals extend the counting numbers past infinity.
$\omega$ is the first infinite one and $\omega+\omega$ is two copies of it in
a row.}
\gl{Parity}{Whether a number is odd or even.}
\gl{Rational relation}{A relation between words that a two-tape finite-state
machine with independent heads can decide.}
\gl{Reader}{The paper's word for the two-tape machine that decides a
comparison.}
\gl{Run}{A stretch of identical digits. $1^a$ means $a$ ones in a row.}
\gl{Seed}{The number a path starts from.}
\gl{Shortcut map $T$}{The Collatz rule with each odd step and the halving
that follows it combined: $x/2$ for even $x$ and $(3x+1)/2$ for odd $x$.}
\gl{State}{One of the finitely many memory settings of a machine.}
\gl{Synchronous}{Reading two numbers together, one digit of each at a time.}
\gl{Tick}{One application of $T$.}
\gl{Transitive}{If $y$ is below $x$ and $z$ is below $y$, then $z$ is below
$x$.}
\gl{Map $U$}{The near-twin of $T$ from Section 3, used as a control.}
\gl{Well-founded}{Having no infinite descending chain. You cannot keep going
down for ever.}
\gl{Width $\ell(x)$}{The number of binary digits of $x$.}
\gl{Window}{A fixed number of digits at one end of a number.}
\gl{Witness}{A specific example that shows a claim of the form ``there
exists'' to be true.}
\medskip
\textbf{Symbols.}\enspace
$T^t x$: apply $T$ to $x$, $t$ times.\enspace
$\neg R(x,y)$: $y$ is not ranked below $x$.\enspace
$\forall$, $\exists$: ``for every'' and ``there exists''.\enspace
$P1^a$: the word $P$ followed by $a$ ones.\enspace
$\lfloor a\rfloor$: $a$ rounded down.\enspace
$d\mid e$: $d$ divides $e$ exactly.\enspace
$\log_2 x$: the power of 2 that gives $x$.\enspace
$\pi(M)$: the number of primes up to $M$.\enspace
$\binom{n}{k}$: the number of ways to choose $k$ things from $n$.\enspace
$O$, $\Omega$, $\Theta$: at most about, at least about, about.\enspace
$D_{\mathrm{width}}$, $D_{\mathrm{ends}}$, $D_{\mathrm{max}}$: the coverage
depths for Level 1, Level 2 and unrestricted machines.\par}

\newpage\renewcommand{\sname}{Background}\pdfbookmark[1]{Background reading}{background}
\labeltext{ADDED FOR THE READING COPY \quad / \quad BACKGROUND READING}\vspace{1pt}
{\LARGE\bfseries\textcolor{ink}{Where to learn more}\par}\vspace{3pt}\ruler
{\sffamily\small\raggedright\setlength{\parskip}{4pt}\color{annink}
The titles are links. Items in each group run roughly from gentlest to most
demanding.

\Hsec{The Collatz problem}
\rd{https://www.veritasium.com/videos/2021/7/30/the-simplest-math-problem-no-one-can-solve}{The Simplest Math Problem No One Can Solve}{(Veritasium, video). The best starting point if the problem is new to you.}
\rd{https://numberphile.com/videos/uncrackable-the-collatz-conjecture}{UNCRACKABLE? The Collatz Conjecture}{(Numberphile, video). A short introduction by a mathematician.}
\rd{https://www.quantamagazine.org/mathematician-proves-huge-result-on-dangerous-problem-20191211/}{Mathematician Proves Huge Result on `Dangerous' Problem}{(Quanta Magazine). Journalism on the strongest known partial result, and on why the problem is so hard.}
\rd{https://en.wikipedia.org/wiki/Collatz_conjecture}{Collatz conjecture}{(Wikipedia). Includes the shortcut form used in this paper.}
\rd{https://arxiv.org/abs/2111.02635}{The $3x+1$ Problem: An Overview}{(J.~C.~Lagarias). The standard survey, written for mathematicians.}

\Hsec{Simple machines and the loop trick}
\rd{https://en.wikipedia.org/wiki/Binary_number}{Binary number}{(Wikipedia). How numbers are written with 0s and 1s.}
\rd{https://en.wikipedia.org/wiki/Pigeonhole_principle}{Pigeonhole principle}{(Wikipedia). Why a machine with few states must repeat one.}
\rd{https://en.wikipedia.org/wiki/Deterministic_finite_automaton}{Deterministic finite automaton}{(Wikipedia). The basic fixed-memory machine.}
\rd{https://en.wikipedia.org/wiki/Pumping_lemma_for_regular_languages}{Pumping lemma for regular languages}{(Wikipedia). The loop trick in its textbook form.}
\rd{https://en.wikipedia.org/wiki/Nondeterministic_finite_automaton}{Nondeterministic finite automaton}{(Wikipedia). Machines that may guess.}
\rd{https://en.wikipedia.org/wiki/Finite-state_transducer}{Finite-state transducer}{(Wikipedia). Two-tape machines, the family the paper's readers belong to.}
\rd{https://arxiv.org/abs/1206.4860}{Asynchronous multi-tape automata intersection}{(C.~A.~Furia). The paper's reference 2, a technical account of machines whose heads move independently.}

\Hsec{Rankings and proofs that something must stop}
\rd{https://en.wikipedia.org/wiki/Termination_analysis}{Termination analysis}{(Wikipedia). How rankings are used to prove that programs finish.}
\rd{https://en.wikipedia.org/wiki/Transitive_relation}{Transitive relation}{(Wikipedia). The ``below-below is below'' condition.}
\rd{https://en.wikipedia.org/wiki/Well-founded_relation}{Well-founded relation}{(Wikipedia). The ``no endless descent'' condition.}
\rd{https://en.wikipedia.org/wiki/Ordinal_number}{Ordinal number}{(Wikipedia). What $\omega$ and $\omega+\omega$ mean.}
\rd{https://en.wikipedia.org/wiki/Ramsey\%27s_theorem}{Ramsey's theorem}{(Wikipedia). The counting principle behind the use of teams of rankings in Section 2.}
\rd{https://lics.siglog.org/2004/PodelskiRybalchenko-TransitionInvariant.html}{Transition invariants}{(A.~Podelski and A.~Rybalchenko). The paper's reference 1, where proving termination with a team of rankings was introduced.}

\Hsec{Number facts used along the way}
\rd{https://en.wikipedia.org/wiki/Modular_arithmetic}{Modular arithmetic}{(Wikipedia). Remainders and congruences.}
\rd{https://en.wikipedia.org/wiki/Least_common_multiple}{Least common multiple}{(Wikipedia). The quantity $L_m$.}
\rd{https://en.wikipedia.org/wiki/Big_O_notation}{Big O notation}{(Wikipedia). The symbols $O$, $\Omega$ and $\Theta$.}
\rd{https://en.wikipedia.org/wiki/Prime-counting_function}{Prime-counting function}{(Wikipedia). The function $\pi(M)$ of Sections 6 and 10.}
\rd{https://en.wikipedia.org/wiki/Binary_entropy_function}{Binary entropy function}{(Wikipedia). The formula behind the constant in Prior result B.}
\rd{https://en.wikipedia.org/wiki/Irrational_rotation}{Irrational rotation}{(Wikipedia). Used in Sections 9 and 13 to find powers of 3 close to powers of 2.}
\rd{https://en.wikipedia.org/wiki/Irrationality_measure}{Irrationality measure}{(Wikipedia). The kind of estimate borrowed in Section 12.}

\Hsec{Computer-checked proofs}
\rd{https://en.wikipedia.org/wiki/Lean_(proof_assistant)}{Lean (proof assistant)}{(Wikipedia). What Lean is and who uses it.}
\rd{https://lean-lang.org/learn}{Learn Lean}{(lean-lang.org). The official starting page.}
\rd{https://adam.math.hhu.de/\#/g/leanprover-community/NNG4}{Natural Number Game}{A browser game that teaches Lean by proving facts about counting numbers.}
\par}
"""

REPLACE = [
    (r"\labeltext{NUMLOGIC \quad / \quad RESEARCH DRAFT \hfill 17 DECEMBER 2026}",
     r"\labeltext{NUMLOGIC \quad / \quad ANNOTATED READING COPY \hfill 17 DECEMBER 2026}"),
    (r"\textcolor{quiet}{Research draft \enspace / \enspace 17 December 2026}",
     r"\textcolor{quiet}{Annotated reading copy, not for publication \enspace / \enspace 17 December 2026}"),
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
        shutil.copyfile(ROOT / "paper" / FIG, work / FIG)
        (work / (OUT + ".tex")).write_text(tex)
        for _ in range(2):
            run = subprocess.run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                                  OUT + ".tex"], cwd=work, stdout=subprocess.PIPE, text=True,
                                 errors="replace")
            if run.returncode:
                raise SystemExit(run.stdout[-3000:])
        log = (work / (OUT + ".log")).read_text(errors="replace")
        for line in log.splitlines():
            if "Overfull" in line or "Missing character:" in line:
                raise SystemExit(line)
        args.outdir.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(work / (OUT + ".pdf"), args.outdir / (OUT + ".pdf"))


if __name__ == "__main__":
    main()
