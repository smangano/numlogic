"""Build the annotated reading copy of the ranking paper. Not for publication.

From the project root: python3 paper/annotate-synchronous.py

The mathematical text of paper/synchronous-rankings.tex is left untouched.
This script inserts plain-English callouts at the anchors listed below, appends
a glossary and a background reading list, and compiles the result with
pdflatex (tcolorbox required). It needs paper/comparison.pdf, which
paper/build-synchronous.py draws. Each anchor must match exactly one line of
the source, so the build fails loudly if the paper is restructured.
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
NAME = "synchronous-rankings"
OUT = NAME + "-annotated"

PREAMBLE = r"""
% ---- additions for the annotated reading copy ----
\usepackage[most]{tcolorbox}
\definecolor{annbg}{rgb}{1.00,0.965,0.89}
\definecolor{annink}{rgb}{0.22,0.17,0.10}
\newtcolorbox{annot}[1][In plain English]{enhanced,breakable,
  colback=annbg,colframe=annbg,boxrule=0pt,arc=0pt,outer arc=0pt,
  borderline west={2.6pt}{0pt}{nlrust},
  left=10pt,right=9pt,top=6pt,bottom=6pt,before skip=8pt,after skip=8pt,
  fontupper=\sffamily\small\color{annink},
  before upper={\setlength{\parskip}{4pt}\raggedright
    {\scriptsize\bfseries\rust{\MakeUppercase{#1}}}\par}}
\newcommand{\term}[1]{\textbf{#1}}
\newcommand{\gl}[2]{\par\hangindent=14pt\noindent\textbf{#1.}\enspace #2\par}
\newcommand{\rd}[3]{\par\hangindent=14pt\noindent\site{#1}{\textbf{#2}}\enspace #3\par}
% Sections follow one another without forced page breaks, and the notes that
% close each section sit under the text instead of at the foot of the page.
\usepackage{needspace}
\renewcommand{\pg}[3]{\par\vspace{20pt plus 6pt}\needspace{14\baselineskip}%
 \renewcommand{\runname}{#2}\pdfbookmark[1]{#1. #3}{sec#1}%
 \tagline{#1\quad / \quad \MakeUppercase{#2}}\vspace{1pt}%
 {\LARGE\bfseries #3\par}\vspace{3pt}\barline}
\renewcommand{\note}[1]{\par\medskip\barline{\small\raggedright #1\par}}
% ---- end of additions ----
"""

# (anchor at the start of a source line, "before" or "after", label, body)
NOTES = [
(r"\heading{Abstract}", "before", "About this annotated copy", r"""
This is a reading copy for people new to the subject. It is not the version
for publication. The paper's own text is unchanged and is set in the usual
serif type. Every shaded box in sans-serif type, like this one, is an added
explanation in everyday language.

You can read only the boxes and still follow the story. A glossary and a list
of background reading, with links, are at the end.

In the original each section fills exactly one page. The boxes change that,
so where the paper's own text says ``the next page'', read ``the next
section''. Its ``page 12'' is Section 11.
"""),
(r"\heading{Abstract}", "before", "The whole paper in one minute", r"""
\term{The puzzle.} Pick any positive whole number. If it is even, halve it. If
it is odd, triple it and add one. Repeat. The \term{Collatz conjecture} says
you always end up at 1. It has been open since the 1930s, although computers
have checked it far beyond a billion billion.

\term{One way to try to prove it.} Find a way of \emph{ranking} numbers so that
the process is always forced to move down the ranking sooner or later, and so
that the ranking has no bottomless pits. A ball that only ever rolls downhill
on a hill with a bottom must stop. This is how computer scientists prove that
programs finish.

\term{What this paper shows.} Suppose the ranking has to be simple enough to
be checked by a very simple machine, one with a small fixed memory that reads
the binary digits of two numbers side by side. Then the plan cannot work.
Whatever such machine you choose, and however many steps you are willing to
wait for progress, there are starting numbers on which the ranking shows no
progress at all for that long.

\term{What it does not show.} It does not prove or disprove the conjecture. It
closes off one family of proof strategies, and says precisely how badly that
family fails.
"""),
(r"\heading{The main result}", "before", "Reading the abstract", r"""
The abstract above is a compressed summary for specialists. Sentence by
sentence:

1. The main result, as described in the box above. ``Shortcut Collatz'' does
an odd step and the halving that always follows it in one go.

2. The proof has two ingredients. A machine with fixed memory must repeat
itself on long inputs (the ``loop''). And, surprisingly, running the Collatz
rule on \emph{negative} numbers predicts exactly what happens to certain huge
positive ones.

3. A control experiment. A near-twin of the Collatz rule, differing in a
single table entry, \emph{can} be ranked this way. So the obstacle is specific
to Collatz and not an artefact of the set-up. ``Height $\omega+\omega$'' means
that ranking needs two infinite ladders stacked on top of each other.

4. The remaining sentences measure the failure: how many steps a ranking can
go without seeing progress, as a function of the number of digits.

5. The same failure occurs for the related $3x-1$ rule.

6. Lean is software that checks proofs line by line. The main results have
been checked by it, and Section 15 lists exactly which.
"""),
(r"\heading{The main result}", "after", "The vocabulary", r"""
$T$ is the Collatz rule in shortcut form. Applying it once is a \term{step} or
\term{tick}. The starting number is the \term{seed}. The numbers you visit are
its \term{iterates}, and $T^5(x)$ means ``apply $T$ five times to $x$''.

A \term{comparison} is the proposed ranking. It is a yes or no rule that,
given two numbers, says whether the second ranks below the first. The symbol
$y\prec x$ reads ``$y$ ranks below $x$''. This need not mean that $y$ is the
smaller number. The comparison must be decided by a machine reading the two
numbers in binary, one column of digits at a time (``in lockstep'').
"""),
(r"\thm{Theorem 1}", "before", "What Theorem 1 says", r"""
Choose any ranking of the permitted kind. Choose a patience $r$, the number of
steps you are prepared to wait for progress. Choose a size $B$ below which you
do not care what happens. Then some starting number $x$ exists whose next $r$
iterates all stay above $B$, and none of them ranks below $x$. For $r$ steps
in a row the ranking sees no progress. Since $r$ was arbitrary, no fixed
amount of patience is ever enough.
"""),
(r"The alternative five-state map", "before", "Why waiting matters", r"""
Ordinary ``less than'' is itself a ranking of the permitted kind, and the
conjecture is equivalent to saying that every number eventually drops below
where it started. The trouble is the word \emph{eventually}. The number
$2^n-1$ climbs for $n$ steps before it comes down, so the wait grows with the
number. One might hope that a cleverer ranking sees progress within some fixed
number of steps. Theorem 1 says that no ranking of this kind does.

The table below compares Collatz ($T$) with the near-twin rule $U$. Only one
of the four cells allows a ranking proof.
"""),
(r"\pg{2}{Proof model}", "after", "The rules of the game", r"""
This section says exactly what kind of ranking is allowed.

\term{Binary words.} Numbers are written in binary, as strings of 0s and 1s.
The number of digits is the \term{width}, written $\ell(x)$.

\term{The machine.} A \term{finite automaton} is the simplest kind of
computer. It reads its input once, one symbol at a time, and its entire memory
is which of $q$ ``states'' it is in. Think of someone who may hold up only one
of $q$ flash cards. Such a machine cannot count without limit.

\term{Alignment.} The machine reads one digit of each number at a time. If the
numbers have different lengths the shorter is padded with blanks. Either the
units digits are lined up (\term{low alignment}) or the leading digits are
(\term{high alignment}).

\term{Two requirements.} The ranking must be \term{transitive}: if $a$ is below
$b$ and $b$ is below $c$, then $a$ is below $c$. It must be
\term{well-founded}: there is no staircase going down for ever. Together
these are what make ``it keeps going down'' imply ``it must stop''.
"""),
(r"\heading{A two-state example}", "after", "The key trick, in a small case", r"""
Start at 4095, which is twelve 1s in binary. Five steps later you are at
31103. A ranking that makes progress at every step must say that 31103 is
below 4095.

Now 31103 is three digits longer than 4095. While reading those last three
columns the machine sees the same thing each time, a blank above a 1. A
machine with two states cannot be in a different state at all three moments,
so it revisits a state. It has gone round a \term{loop}.

A machine cannot tell how many times it has gone round a loop. So if two extra
1s are inserted there, it gives the same answer. It is forced to say that
129407 is also below 4095, although 129407 is nowhere on the path from 4095.
The ranking has been made to say something nobody asked it to say.

That is not yet a contradiction. The rest of the proof shows the trick can be
repeated for ever, producing an endless downward staircase, which a
well-founded ranking is not allowed to contain.
"""),
(r"\pg{3}{Arithmetic of the lift}", "after", "Why negative numbers appear", r"""
The loop trick inserts a block of 1s into a binary number. To repeat the
trick we must know what the Collatz rule does to the new, longer number.

A number of the form $H2^W-c$ is ``a little less than a round number''. In
decimal, $1000000-3=999997$. In binary such numbers contain a long block of
1s. Their low digits look just like those of the negative number $-c$, in the
way a car odometer reading $999997$ is three clicks short of rolling over.

Each Collatz step looks only at the last digit to decide between its two
branches. So for the first $W$ steps the huge number makes the same sequence
of odd and even choices as the small negative number $-c$.
"""),
(r"\thm{Lemma 2}", "before", "What Lemma 2 says", r"""
An exact formula. After $t$ steps the huge number equals a power of 3, times
$H$, times a power of 2, minus a small correction $m_t$. The correction is
just the path of $-c$ with its sign removed. So the journey of the huge number
is predicted completely by the journey of a small negative one. The paper
calls this a \term{lift}.
"""),
(r"\thm{Lemma 3}", "before", "What Lemma 3 says", r"""
Here $s_t$ counts the odd steps so far. Each odd step multiplies by about
$3/2$ and each even step halves, so $g_t=3^{s_t}/2^t$ is the net growth factor
after $t$ steps. The lemma shows this factor eventually grows beyond any
bound on every negative path, and it gives a precise budget for how often the
factor can be small. This growth is what later makes the lifted numbers much
longer than the seed.
"""),
(r"\heading{Why negative cycles cause no exception}", "after", "A natural worry", r"""
On negative numbers the Collatz rule has closed loops. For instance $-1$ goes
straight back to $-1$. If the negative path goes round in circles, how can
anything grow? The answer is that $g_t$ does not measure the size of the
negative number. It measures how fast two paths that make the same choices
drift apart, and that keeps growing even while the negative number circles.
"""),
(r"\pg{4}{Low alignment}", "after", "Two tools for the main proof", r"""
\term{Lemma 4, the excursion.} Start just below a suitable round number.
After a certain number of steps the path arrives at a number that is much
longer than the seed and begins with as many 1s as we like. This works for
every sufficiently long seed of the family. The proof uses the fact that
powers of 3 sometimes land just under powers of 2. For example $3^{12}=531441$
is just above $2^{19}=524288$, and other powers land just below.

\term{Lemma 5, the pump.} This is the loop trick from Section 2 in general form.
If the machine says a number of the form $H2^v-c$ is below $x$, and that
number sticks out far enough beyond the end of $x$ with 1s there, then the
machine also says so after more 1s are inserted. The new numbers have the
same form $H2^V-c$, which is exactly the family Lemma 4 is about.
"""),
(r"\heading{Proof of Theorem 1 for low alignment}", "after", "The argument in words", r"""
This is a proof by contradiction. Suppose some ranking always showed progress
within $r$ steps.

1. Call a number \emph{good} if it has an excursion as in Lemma 4.

2. Among the good numbers pick one, $x$, that is as low in the ranking as
possible. A well-founded ranking always has such a lowest choice.

3. Follow $x$ along its excursion. Progress happens at least once every $r$
steps, and chaining the progress together shows that some number $y$ near the
end of the excursion ranks below $x$.

4. That $y$ is long and has the right shape, so the pump of Lemma 5 applies.
Infinitely many longer numbers of the same shape also rank below $x$.

5. By Lemma 4 one of those is good. So a good number ranks below $x$, the
lowest good number. That is impossible.

Hence no such ranking exists. The small square marks the end of a proof.
"""),
(r"\heading{The alternative map and its one changed entry}", "after", "The control experiment", r"""
Both rules can be carried out digit by digit, the way one multiplies by hand
while keeping track of a carry. The table shows how the carry is updated.
Rule $U$ differs from Collatz in one entry, shown in colour.

$U$ is not the Collatz rule and nobody cares about it for its own sake. It is
a control experiment. It looks just as complicated, yet Section 7 shows that
it \emph{does} have a simple ranking. So Theorem 1 is detecting something
about Collatz itself and is not a weakness of the method that would defeat
every rule.
"""),
(r"\pg{6}{High alignment}", "after", "Lining up the other end", r"""
So far the units digits were lined up. What if the machine lines up the
leading digits? Then the extra digits of the longer number hang off the low
end, and the loop trick inserts 1s there.

A binary number ending in many 1s is odd many times in a row, so it climbs for
many steps. This gives the same kind of contradiction with a shorter proof,
and it works for both $T$ and $U$. With leading digits aligned, not even the
friendly rule $U$ can be ranked. The note that closes the section explains
that for $U$ this is a limitation of the rigid side-by-side reading and not
of the rule.
"""),
(r"\pg{7}{The positive result}", "after", "A ranking that works, for the twin rule", r"""
For $U$ with units digits aligned there is a ranking that goes down at every
single step. The recipe gives each number a short list of numbers called its
\term{key}, written $K(x)$. Keys are compared as words are in a dictionary:
by the first entry, then the second if the first entries tie, and so on.

Look at where the 1s sit in the binary form. A number is \term{sparse} if its
1s are all in even positions or all in odd positions. Otherwise it is
\term{mixed}. Every mixed number ranks above every sparse one. Under $U$ a
mixed number's marker $p$ falls at each step until the number turns sparse.
After that the sparse part of the key counts down.

The example further down is worth a look. From 17 the rule goes \emph{up} to
42, yet the key goes \emph{down}. A ranking does not have to agree with size.
"""),
(r"\pg{8}{Optimality}", "after", "Simple enough, and as short as possible", r"""
Two things happen in this section.

First, the ranking of Section 7 really can be computed by a machine with fixed
memory. It needs only a handful of yes or no flags. The table follows the
path $7\to11\to17\to42\to21$ and shows which entry of the key drops each
time.

Second, Theorem 8 asks how tall the ranking has to be. \term{Ordinals} extend
the counting numbers to measure ladders with infinitely many rungs. The
symbol $\omega$ is the height of the ladder $0,1,2,3,\ldots$ and
$\omega+\omega$ is two such ladders, one on top of the other. The ranking of
Section 7 uses exactly two, the sparse block and the mixed block above it.
Theorem 8 shows that no ranking of this kind for $U$ can manage with less.
"""),
(r"\pg{9}{Width bound}", "after", "How big is the counterexample?", r"""
Theorem 1 says that failing seeds exist. It does not say how large they are,
and the proof could in principle produce astronomically large ones. This
section gives a guarantee. Starting from any chosen number of digits $K$,
there is a failing example whose numbers have at most $K+r+(160q)^r$ digits.

The idea is to build one larger fixed-memory machine that checks an entire
failing example at once: $r+1$ numbers stacked on top of each other, each the
Collatz step of the one before, with every comparison saying ``no progress''.
A machine with $S$ states that accepts some very long input also accepts a
shorter one, because loops in its run can be cut out. The 160 is the number
of states needed to check that one number is the Collatz step of another.

One consequence is stated at the end of the section. A ranking that passes every test
over a long range of sizes must have many states.
"""),
(r"\pg{9b}{Lean proof}", "after", "A sharper version", r"""
The 160 improves to 6. Instead of a general-purpose checker, take a genuine
Collatz path and cut the same block of digits out of every number on it. For
the shortened numbers still to form a Collatz path, only one small quantity
$D$ has to agree at the two cuts. It plays the role of a carry and takes at
most six values. In the worked example, cutting two digits out of $63\to95$
leaves $15\to23$, which is again a correct step. This sharper argument is the
one checked in Lean.
"""),
(r"\pg{10}{Changing the sign}", "after", "A sceptic's test", r"""
The main proof leaned on negative numbers, where the Collatz rule has closed
loops. A sceptic might ask whether the whole obstruction is only those loops
in disguise.

To test this the paper switches to the $3x-1$ rule on positive numbers, which
is the mirror image of Collatz on negative numbers. This rule does have loops
among the positive numbers. For example $5\to7\to10\to5$.

Theorem 10 shows that the same failures occur while staying away from every
loop up to any chosen length $L$. So loops are not the explanation. The
mechanics change slightly. The numbers used are just \emph{above} a round
binary number, and the loop trick inserts 0s where it used to insert 1s.
"""),
(r"\pg{11}{Waiting time}", "after", "How long can the wait be?", r"""
Now the question is turned round. For a seed with $n$ binary digits, how many
steps can a ranking go without showing progress?

Theorem 11 gives two answers. With leading digits aligned the wait can be
about $n$ steps. That matches what ordinary ``less than'' already suffers on
$2^n-1$, so no ranking of this kind is essentially better than plain size.
With units digits aligned the wait guaranteed in this section is smaller, a root
of $n$ that weakens quickly as the machine gets more states. Section 12
improves it to $n$ steps for suitable sizes.
"""),
(r"\heading{A shift along the same orbit}", "after", "A bookkeeping step", r"""
Suppose $x$ shows no progress between step $a$ and step $b$ but may have shown
some earlier. Move the starting point forward to the last place where
progress happened. From that new seed there is no progress at all for the
rest of the stretch.
"""),
(r"\heading{Proof for high alignment}", "after", "Sketch", r"""
This is the argument of Section 6 with the lengths kept under control. The
seed is first shortened so that its number of digits is known. To do that
safely the proof tracks the whole set of states the machine could be in. There
are at most $2^q$ such sets, which is where the $2^q$ in the bound comes from.
"""),
(r"\pg{11b}{Low alignment}", "after", "The harder case, part one", r"""
With units digits aligned the block of 1s may sit in the middle of the seed,
which makes the proof longer. It fills Sections 11b and 11c. The plan:

1. Find a seed containing a long run of 1s, with only a bounded amount of
other material on either side. It then has the form $H2^V-c$ with $H$ and
$c$ small.

2. Use the budget from Lemma 3 to show that at most steps the leading digits
of the iterate stick out well beyond the end of the seed.

3. In Section 11c, count how often those visible leading digits contain a
run of $q$ ones. Such a run prevents the ranking from declaring progress.
"""),
(r"\pg{11c}{Low alignment}", "after", "The harder case, part two", r"""
The leading digits of $3^s$ for $s=1,2,3,\ldots$ behave like marks made on
a wheel that is turned by the same irrational angle each time. They spread
evenly round the wheel. As a result most powers have a block of $q$ ones
among their leading digits, and the exceptions can be counted.

The section shows that the exceptions are too few to interrupt every stretch of
$r$ consecutive steps. During an uninterrupted stretch every iterate shows
$q$ ones beyond the end of the seed, so none of them can rank below it. That
is a wait of $r$ steps.
"""),
(r"\pg{12}{Counting failures}", "after", "How common are the failures?", r"""
Among all seeds with $n$ binary digits, how many go $n$ steps with no
progress?

Theorem 12 says at least about $2^{0.95n}$ of them, for some $n$ in every
late stretch of sizes. That is an enormous number, yet a vanishing fraction
of the $2^{n-1}$ seeds with $n$ digits. Failures are rare but plentiful.

Ordinary ``less than'' fails on about the same number of seeds. So on this
scale no ranking of the permitted kind does better than simply comparing
sizes. The constant $h=0.94995\ldots$ is an \term{entropy}. It counts the
patterns of odd and even steps that contain enough odd steps to stop a number
from shrinking.
"""),
(r"\pg{13}{Scope and prior work}", "after", "What is and is not being claimed", r"""
This section places the result among earlier research. It separates three
questions that are easy to confuse.

\term{Recognition.} Can a simple machine check that $y$ is one Collatz step
from $x$? Yes, as Section 9 showed.

\term{Reachability.} Does the path from $x$ ever arrive at $y$?

\term{Ranking.} Is there an ordering that the path always descends? This is
the question of the paper. A ranking is allowed to contain extra comparisons
between unrelated numbers, and the proof turns exactly that freedom against
it.
"""),
(r"\heading{Numerical scores and rewriting}", "after", "A different kind of ranking", r"""
Other researchers have ruled out rankings that give each number a
\emph{score}, computed by a machine that adds up weights as it reads the
digits. This paper's model is different. Its machine reads two numbers
together and answers yes or no. Neither model contains the other. The example
below shows that even ``which number has more 1s'' lies outside this paper's
model.

The scope note that closes the section matters. Nothing here says the Collatz
conjecture cannot be proved. A proof might use more memory, a different way of
writing numbers, or a ranking with no fixed limit on the wait.
"""),
(r"\pg{14}{Concurrent work}", "after", "Other work from the same year", r"""
Several related results appeared in 2026, most of them produced with AI
assistance and checked by computer, and none yet reviewed by a journal. In
brief:

\term{Sharpe} rules out scores that stay close to the size of the number and
shrink by a fixed factor within a fixed number of steps.
\term{Nashida} rules out several kinds of numerical score computed by
weighted machines.
\term{Chang} surveys 29 approaches and where each gets stuck.
\term{Mazur} states a positive result, that a fixed fraction of all numbers
reach 1 quickly.

The paper explains how each differs from its own result and claims no
priority over any of them.
"""),
(r"\pg{15}{Verification and sources}", "after", "How do we know the proofs are right?", r"""
\term{Lean} is a proof assistant, a program that checks every logical step of
a proof written in a formal language. It does not get tired or take anything
on trust. The first table lists where in the project's code each statement is
checked. The second says which results were checked by Lean and which rest on
the written argument alone.

The three ``axioms'' named below are the standard ones that almost all
mathematics in Lean relies on. Reporting them shows that no extra assumption
was slipped in.

One thing Lean cannot check is whether the English statements in this paper
say the same thing as the formal ones. That still takes a human reader.
"""),
]

GLOSSARY = r"""
\newpage\renewcommand{\runname}{Glossary}\pdfbookmark[1]{Glossary}{glossary}
\tagline{ADDED FOR THE READING COPY \quad / \quad GLOSSARY}\vspace{1pt}
{\LARGE\bfseries Terms and symbols used in this paper\par}\vspace{3pt}\barline
{\sffamily\small\raggedright\setlength{\parskip}{3.5pt}\color{annink}
\gl{Alignment}{Which ends of two binary numbers are lined up when they are
read together. \emph{Low alignment} lines up the units digits. \emph{High
alignment} lines up the leading digits.}
\gl{Automaton, finite}{The simplest model of a computer. It reads its input
once, one symbol at a time, and remembers only which of finitely many
\emph{states} it is in. The paper writes $q$ for the number of states.}
\gl{Binary, bit}{Writing numbers with the digits 0 and 1 only. Each digit is
a bit. For example 13 is 1101.}
\gl{Bounded wait}{A fixed number of steps $r$ within which the ranking is
required to show progress.}
\gl{Carry}{The amount passed to the next column when adding or multiplying by
hand.}
\gl{Collatz conjecture}{The claim that halving even numbers and replacing odd
$x$ by $3x+1$ always leads to 1. Also called the $3x+1$ problem.}
\gl{Comparison, comparator}{The yes or no rule that decides whether one
number ranks below another. Here it is computed by a finite automaton.}
\gl{Contradiction, proof by}{Assume the opposite of what you want, and show
that this leads to something impossible.}
\gl{Corollary, lemma, theorem}{A theorem is a main proved statement. A lemma
is a stepping stone toward one. A corollary follows quickly from one.}
\gl{Cutoff $B$}{A size below which the ranking is not asked to do anything.}
\gl{Cycle}{A path that returns to where it started, such as $1\to2\to1$
under the shortcut rule. Its \emph{period} is its number of steps.}
\gl{Entropy}{Here, a number between 0 and 1 that measures how many patterns
of a given kind exist. $2^{hn}$ patterns of length $n$ means entropy $h$.}
\gl{Excursion}{A stretch of a path that climbs to a much longer number.}
\gl{Failure}{A stretch of $r$ steps in which no number ranks below the
seed.}
\gl{Height}{How tall a well-founded ranking is, measured by an ordinal.}
\gl{Incomparable}{Two numbers neither of which ranks below the other. A
partial order allows this.}
\gl{Irrational}{Not a ratio of whole numbers. That $\log_2 3$ is irrational
means no power of 3 equals a power of 2.}
\gl{Iterate}{A number obtained by applying the rule repeatedly. $T^3(x)$ is
the third iterate of $x$.}
\gl{Key}{The short list of numbers $K(x)$ that Section 7 uses to rank
$x$.}
\gl{Lean, Mathlib}{Lean is software that checks mathematical proofs. Mathlib
is its community library of already checked mathematics.}
\gl{Lexicographic}{Dictionary order. Compare first entries, and move to the
next entry only on a tie.}
\gl{Lift}{The paper's word for copying the path of a small negative number
up to a huge positive one (Lemma 2).}
\gl{Lockstep, synchronous}{Reading two numbers together, one digit of each at
a time.}
\gl{Loop, pumping}{A finite automaton reading a long enough input must
revisit a state. The stretch between the two visits is a loop. It can be
repeated any number of times without changing the answer. Doing so is called
pumping.}
\gl{Map}{A rule that turns one number into another.}
\gl{Minimal}{With nothing ranked below it. Every nonempty collection has a
minimal member when the ranking is well-founded.}
\gl{Nondeterministic}{Describes an automaton that is allowed to guess. It
accepts if some sequence of guesses works.}
\gl{Orbit, trajectory}{The whole path of a number under repeated application
of the rule.}
\gl{Ordinal, $\omega$}{Ordinals extend the counting numbers past infinity in
order to measure well-founded rankings. $\omega$ is the first infinite one
and $\omega+\omega$ is two copies of it in a row.}
\gl{Padding, $\square$}{A blank symbol used where the shorter number has run
out of digits. It is not the same as the digit 0.}
\gl{Parity}{Whether a number is odd or even.}
\gl{Partial order}{A ranking that may leave some pairs incomparable.
\emph{Strict} means nothing ranks below itself.}
\gl{Quantifier}{The phrases ``for every'' and ``there exists''. Their order
changes the meaning of a statement.}
\gl{Ranking}{An ordering of the numbers that the rule is supposed to
descend. A \emph{one-step} ranking goes down at every step.}
\gl{Regular}{Decidable by a finite automaton.}
\gl{Seed}{The number a path starts from.}
\gl{Shortcut map $T$}{The Collatz rule with each odd step and the halving
that follows it combined: $x/2$ for even $x$ and $(3x+1)/2$ for odd $x$.}
\gl{Tick}{One application of the rule.}
\gl{Transitive}{If $a$ is below $b$ and $b$ is below $c$, then $a$ is below
$c$.}
\gl{Map $U$}{The near-twin of $T$ from Section 5, used as a control.}
\gl{Map $S$}{The shortcut $3x-1$ rule of Section 10.}
\gl{Well-founded}{Having no infinite descending chain. You cannot keep going
down for ever.}
\gl{Width $\ell(x)$}{The number of binary digits of $x$.}
\gl{Witness}{A specific example that shows a claim of the form ``there
exists'' to be true.}
\medskip
\textbf{Symbols.}\enspace
$y\prec x$: $y$ ranks below $x$.\enspace
$y\not\prec x$: it does not.\enspace
$T^i(x)$: apply $T$ to $x$, $i$ times.\enspace
$\lfloor a\rfloor$: $a$ rounded down.\enspace
$\oplus$: add two bits and ignore the carry.\enspace
$x \bmod 2$: the last binary digit of $x$.\enspace
$\log_2 x$: the power of 2 that gives $x$.\enspace
$\binom{n}{k}$: the number of ways to choose $k$ things from $n$.\enspace
$O(\cdot)$, $o(\cdot)$: ``at most about'' and ``much less than''.\par}

\newpage\renewcommand{\runname}{Background}\pdfbookmark[1]{Background reading}{background}
\tagline{ADDED FOR THE READING COPY \quad / \quad BACKGROUND READING}\vspace{1pt}
{\LARGE\bfseries Where to learn more\par}\vspace{3pt}\barline
{\sffamily\small\raggedright\setlength{\parskip}{4pt}\color{annink}
The titles are links. Items in each group run roughly from gentlest to most
demanding.

\heading{The Collatz problem}
\rd{https://www.veritasium.com/videos/2021/7/30/the-simplest-math-problem-no-one-can-solve}{The Simplest Math Problem No One Can Solve}{(Veritasium, video). The best starting point if the problem is new to you.}
\rd{https://numberphile.com/videos/uncrackable-the-collatz-conjecture}{UNCRACKABLE? The Collatz Conjecture}{(Numberphile, video). A short introduction by a mathematician.}
\rd{https://www.quantamagazine.org/mathematician-proves-huge-result-on-dangerous-problem-20191211/}{Mathematician Proves Huge Result on `Dangerous' Problem}{(Quanta Magazine). Journalism on the strongest known partial result, and on why the problem is so hard.}
\rd{https://en.wikipedia.org/wiki/Collatz_conjecture}{Collatz conjecture}{(Wikipedia). Includes the shortcut form and the extension to negative numbers used in this paper.}
\rd{https://arxiv.org/abs/2111.02635}{The $3x+1$ Problem: An Overview}{(J.~C.~Lagarias). The standard survey, written for mathematicians.}

\heading{Simple machines and the loop trick}
\rd{https://en.wikipedia.org/wiki/Binary_number}{Binary number}{(Wikipedia). How numbers are written with 0s and 1s.}
\rd{https://en.wikipedia.org/wiki/Deterministic_finite_automaton}{Deterministic finite automaton}{(Wikipedia). The fixed-memory machine of Section 2.}
\rd{https://en.wikipedia.org/wiki/Pumping_lemma_for_regular_languages}{Pumping lemma for regular languages}{(Wikipedia). The loop trick in its textbook form.}
\rd{https://en.wikipedia.org/wiki/Nondeterministic_finite_automaton}{Nondeterministic finite automaton}{(Wikipedia). The guessing machines of Section 9.}

\heading{Rankings and proofs that something must stop}
\rd{https://en.wikipedia.org/wiki/Termination_analysis}{Termination analysis}{(Wikipedia). How rankings are used to prove that programs finish.}
\rd{https://en.wikipedia.org/wiki/Partially_ordered_set}{Partially ordered set}{(Wikipedia). Rankings that allow incomparable pairs.}
\rd{https://en.wikipedia.org/wiki/Well-founded_relation}{Well-founded relation}{(Wikipedia). The ``no endless descent'' condition.}
\rd{https://en.wikipedia.org/wiki/Lexicographic_order}{Lexicographic order}{(Wikipedia). Dictionary order, as used for the key in Section 7.}
\rd{https://en.wikipedia.org/wiki/Ordinal_number}{Ordinal number}{(Wikipedia). What $\omega$ and $\omega+\omega$ mean.}
\rd{https://en.wikipedia.org/wiki/Mathematical_induction}{Mathematical induction}{(Wikipedia). The principle behind ``choose a minimal example''.}

\heading{Number facts used along the way}
\rd{https://en.wikipedia.org/wiki/Dirichlet\%27s_approximation_theorem}{Dirichlet's approximation theorem}{(Wikipedia). Used in Section 11c to approximate $\log_2 3$ by fractions.}
\rd{https://en.wikipedia.org/wiki/Binary_entropy_function}{Binary entropy function}{(Wikipedia). The formula behind the constant $h$ in Section 12.}

\heading{Computer-checked proofs}
\rd{https://en.wikipedia.org/wiki/Lean_(proof_assistant)}{Lean (proof assistant)}{(Wikipedia). What Lean is and who uses it.}
\rd{https://lean-lang.org/learn}{Learn Lean}{(lean-lang.org). The official starting page.}
\rd{https://adam.math.hhu.de/\#/g/leanprover-community/NNG4}{Natural Number Game}{A browser game that teaches Lean by proving facts about counting numbers.}
\par}
"""

REPLACE = [
    (r"NUMLOGIC PREPRINT \hfill 17 DECEMBER 2026",
     r"NUMLOGIC PREPRINT \quad / \quad ANNOTATED READING COPY \hfill 17 DECEMBER 2026"),
    (r"\muted{Preprint \enspace / \enspace 17 December 2026}",
     r"\muted{Annotated reading copy, not for publication \enspace / \enspace 17 December 2026}"),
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
        shutil.copyfile(ROOT / "paper" / "comparison.pdf", work / "comparison.pdf")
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
