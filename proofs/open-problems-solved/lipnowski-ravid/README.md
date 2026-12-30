> Priority note (30 December 2026). Answered earlier by others. FrontierEcon (Synth Laboratories), [FE270](https://github.com/synth-laboratories/econ/tree/main/solutions/FE270/v1/), an AI-generated solution dated 21 December 2026 and labelled by them 'Lean checked, human review pending'; we have not checked their Lean file, answers the question, according to their write-up, with a game of six states and five actions. Our answer came later, on 26 December 2026, and our search had missed it. What this page adds is a proof that we checked in Lean, and the remark on paper that five actions are the fewest, which we did not find in their write-up. Not counted as solved here.

# An adviser's plain recommendations do not reach every pair of payoffs

An answer to a question that Elliot Lipnowski and Doron Ravid called open. The proof in words is in [the PDF](lipnowski-ravid.pdf) (source: [`main.tex`](main.tex)); [`Main.lean`](Main.lean) checks the whole statement.

## The words of the authors

*Cheap Talk With Transparent Motives*, Econometrica 88(4), 2020, Online Supplement, Appendix C.2.3, page 6 (published version with supplement).

> "Second, any S equilibrium payoff is attainable in an equilibrium in which S recommends pure actions that are followed with positive probability. Whether this result holds in general for payoff pairs is an open question."

What it means to recommend pure actions that are followed with positive probability is fixed in their Proposition 2, part 3 (page 4): the messages that are sent are actions, and each recommended action is played with positive probability.

## Our statement

No. There are six states (i, j), with i in {1, 2} and j in {1, 2, 3}, all equally likely. Two actions h1, h2 give the adviser 1 and three actions l1, l2, l3 give the adviser -1. In state (i, j) the client gets 1 from h_i and from l_j, and 0 from the others. The pair of payoffs (0, 1) is had in an equilibrium. It is had in no equilibrium in which all messages sent are actions, whether or not the recommendations are followed.

The example has ties. Whether the statement holds for almost all payoffs is a different question, and it is not answered here.

## The print and the Lean file

| In print | In `Main.lean` |
|---|---|
| states with a prior of full support; actions; payoffs | `Θ`, `μ₀`, `A`, `uS`, `uR` |
| equilibrium (page 1635), conditions 1 to 3 | `IsEquilibriumAny`: `bayes`, `receiver`, `sender` |
| the set of messages: all actions, mixtures and beliefs, so infinite | `N`: any set into which the actions and the six states can be put, finite or not |
| a pair of payoffs | `payS'`, `payR'` |
| the messages that are sent are actions | every message sent is some `act a` |
| recommendations are followed with positive probability | not asked for: the pair is lost even without it |
| the answer | `PureRec.answer_any`; `PureRec.answer` is the same for finite sets of messages |

In `answer_any` each state sends finitely many messages. Nothing is lost by this: the equilibrium found uses six messages, and pure recommendations use at most five. That its strategies are measurable is not in the file; they are constant except at five messages.

## Is it still open?

No earlier answer was found. Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution.

- The pages, later papers and slides of both authors.
- The sentences in which 134 works cite the paper (Semantic Scholar). Most of these works were seen only by title and by these sentences.
- Crossref, Zenodo and the web, by title, authors and topic, also for corrections, lecture notes and theses.

OpenAlex and the search page of arXiv gave nothing on that day, and Google Scholar was not used. If you know an earlier answer, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).

## How to run the Lean file

In `proofs/lean/`, with [elan](https://github.com/leanprover/elan) installed:

    lake exe cache get
    lake env lean ../open-problems-solved/lipnowski-ravid/Main.lean

It prints the axioms behind the theorems: `propext`, `Classical.choice` and `Quot.sound`. In the main folder, `make verify-open-problems` does the same for every problem here and stops if a proof is unfinished.

## Credit

The model, the result for the adviser's payoff alone and the question are Lipnowski and Ravid's. Their Proposition 3 shows that every pair is had if the adviser may also recommend even mixtures of two actions.

## Who checked it

The proof was found, written, put into Lean and read by AI systems. Another session than the one that wrote it compared the formal statement with the printed words. No human referee has seen it.
