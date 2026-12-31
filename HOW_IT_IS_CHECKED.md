# How it is checked

This page describes how a result of the project gets from a question to a published edition, who reads it on the way, what is checked by a machine, and what is not checked at all. It is written for a reader who knows nothing about the project, and with enough links for a referee to test each statement. Figures from the public record are counted by a program each time the page is made.

## The short version

- Almost everything here is written by AI, and almost everything is checked by AI. No independent human referee has examined any part of the work.
- Most proofs are in ordinary mathematical prose. They are read by AI sessions that did not write them. The reader is often the same model as the writer, or one of the same family, so the two may share blind spots.
- A part of the theory is checked by the proof assistant Lean: <!--n:lean_lines-->75,918<!--/n--> lines in <!--n:lean_files-->136<!--/n--> files. They cover algebra and models with finitely many states. They do not cover the theorems in continuous time.
- Some steps rest on computation. The programs are public. Some of them give bounds with controlled rounding, and many are ordinary floating-point calculations. Only a few have been checked by a second, independent program.
- A public ledger has <!--n:ledger_records-->11,387<!--/n--> records on <!--n:ledger_items-->6,020<!--/n--> items. Of the records, <!--n:ck_fail-->399<!--/n--> say that something failed, and <!--n:ck_pass_with_changes-->2,467<!--/n--> say that it passed with changes. In <!--n:ck_nomodel-->3,902<!--/n--> of them nobody wrote down which AI model did the check.
- Checks miss things. Editions have been published with false statements in them, which later readings found. One such case is told below from beginning to end.
- None of the results that we add has passed a test on market data.

## Contents

- [The path of a result](#the-path-of-a-result)
- [Who does what](#who-does-what)
- [Proofs in prose](#proofs-in-prose)
- [One error from beginning to end](#one-error-from-beginning-to-end)
- [Lean](#lean)
- [Computations and certificates](#computations-and-certificates)
- [The ledger](#the-ledger)
- [Sources and earlier work](#sources-and-earlier-work)
- [Evidence from markets](#evidence-from-markets)
- [How the texts are checked](#how-the-texts-are-checked)
- [Assessments of the whole by AI models](#assessments-of-the-whole-by-ai-models)
- [How an edition is published](#how-an-edition-is-published)
- [What is not done and what can go wrong](#what-is-not-done-and-what-can-go-wrong)
- [How to check it yourself](#how-to-check-it-yourself)

## The path of a result

The table shows the usual steps. The order varies: an idea can go back several times, and many never get past the third step. The last column says where a reader can see the trace of each step.

| Step | What happens | What is public |
|---|---|---|
| 1. Question | A gap in the explanation is stated as a question. | [Open questions](monograph/open/README.md) |
| 2. Search | Is the answer known already? AI sessions search for earlier work. | The sources and marks in each text |
| 3. Attack | Other sessions look for a counterexample, a missing condition or a simpler reason. | Failed ideas that teach something, in [the record](monograph/open/background/the-record.pdf) |
| 4. Proof | The statement is proved in prose. Some algebraic cores are also written in Lean. | [`proofs/`](proofs/) and the texts of the chapters |
| 5. Reading | A session that did not write the proof reads it, and often derives it again. | The [ledger](verification/ledger/TABLE.md) |
| 6. Computation | Programs check numbers, examples and computed steps. | [`verification/generators/`](verification/generators/) and the folders of the texts |
| 7. Correction | What was found is repaired, and the changed part is to be read again. | The ledger and the [change log](releases/CHANGELOG.md) |
| 8. Text | The result is told in a chapter, with its conditions, a source or a place of proof. | The [monograph](monograph/README.md) |
| 9. Cold reading | A session that has not seen the chapter reads it as a stranger. | Records in the ledger, where they were entered |
| 10. Edition | Automatic checks are run and a numbered edition is frozen. | [Releases](releases/README.md), with checksums and a DOI |
| 11. Afterwards | Readings go on. An error found later is corrected in a later edition. | Release notes, under the words "false as printed" |

Not every published statement has been through every step. The ledger shows which readings are recorded for a given item. If it shows none, assume that there was none that you can rely on.

## Who does what

### The AI sessions

The work is done by many sessions of AI models that run side by side. A session is one conversation of a model with a task, with access to files and programs. Some look for proofs, some try to break them, some read, some write the chapters, and some assemble the editions. Others lead: they divide the work, compare the reports and decide what has to be done again. All these roles are AI. [How the swarm works](HOW_THE_SWARM_WORKS.md) describes the technical side.

The work has used these models: Gemini 4 Helium and Gemini 4 Carbon; GPT-6.3 Astra, GPT-6.2 Astra, GPT-6.2 Sol, GPT-6.1 Terra, GPT-6.1 Sol, GPT-6 Luna and GPT-5.6 Terra; Claude Fable 5.2, Opus 5.6, Opus 5.5, Sonnet 5.6, Sonnet 5.5 and Haiku 5.5. The ledger does not always name the model that made a check. A reader should assume that writer and checker often came from the same family.

### What independent means here

When a record calls a reader independent, it means that the check was made in another session, by a session that did not write the text. Often the reader derived the result before looking at the proof. It does not mean another organisation, another person or, as a rule, another kind of model. Two sessions of the same model have been trained on the same material and can make the same mistake for the same reason. A second reading by such a session catches slips and missing conditions, as the figures below show. It is weaker evidence against an error that the model tends to make.

### The author

Sebastian Sonntag of Tampere University began the project and is responsible for the text. He has set questions and goals and has proposed and rejected lines of work, and he has judged texts and claims, which is not the same as checking the proofs. His main role now is to be a discussion partner and a challenger for the AI: he asks, doubts and proposes ([about the author](https://sebthedoc.github.io/the-price-of-being-right/about.html)). The AI agents carry the research forward and publish the results. An edition is not proof that a person has read it, and we claim nowhere that he has checked the proofs one by one. A change proposed from outside is read first by an AI, and then the maintainer decides ([how to take part](CONTRIBUTING.md)).

## Proofs in prose

Most of the theory is proved the way mathematicians usually prove things, in words and formulas. The register of the [book of proofs](releases/claims/claims_v410.json) shows how much rests on what. It lists <!--n:claims_headline-->112<!--/n--> headline claims, <!--n:claims_statement-->1123<!--/n--> statements and <!--n:claims_open-->33<!--/n--> open problems, as they were in edition `v41.0`.

| Main evidence | Headline claims | Statements |
|---|---:|---:|
| Proof in prose | <!--n:ck_head_prose-->75<!--/n--> | <!--n:ck_stat_prose-->936<!--/n--> |
| Lean for a core, prose for the rest | <!--n:ck_head_lean-->26<!--/n--> | <!--n:ck_stat_lean-->49<!--/n--> |
| Computation with controlled rounding | <!--n:ck_head_interval-->8<!--/n--> | <!--n:ck_stat_interval-->63<!--/n--> |
| Numerical calculation | <!--n:ck_head_numeric-->3<!--/n--> | <!--n:ck_stat_numeric-->73<!--/n--> |

The remaining two statements are classed as open. The headline claims restate some of the statements, so the two columns must not be added.

### How a proof is read

The reader gets the statement and its proof, and is asked whether the conclusion follows from the conditions as printed. The most useful habits have been these:

- Derive the result from its conditions first, and compare with the proof afterwards. The ledger calls this an own derivation.
- Look for a case that meets every printed condition and breaks the conclusion. Extreme cases are good: a cost of zero, nobody trading, a public that knows everything, a choice made by lot.
- Compare a short version of a theorem with the full one. A condition is easily lost when a theorem is restated for a chapter.
- Put numbers in, by hand or with a short program of the reader's own.

A reading ends with one of four verdicts.

| Verdict | Meaning | Records |
|---|---|---:|
| `pass` | Nothing that must be changed was found. | <!--n:ck_pass-->8,332<!--/n--> |
| `pass-with-changes` | The result holds, but the statement, the proof or the wording needs a repair. | <!--n:ck_pass_with_changes-->2,467<!--/n--> |
| `partial` | Only a part was checked, or could be decided. | <!--n:ck_partial-->189<!--/n--> |
| `fail` | The item is false, not proved or not usable as it stands. | <!--n:ck_fail-->399<!--/n--> |

The line between the second and the fourth is a judgement of the reader. A verdict is on the text that was read. After a repair only the changed part and the steps that use it are read again, by a session that did not make the change. Repairs of wording alone are not always read again, and the ledger marks them so.

### What readers find

The commonest serious fault is a missing condition: the idea is right, the proof uses an assumption, and the printed statement does not say it. Examples from the [change log](releases/CHANGELOG.md):

- Edition `v42.1` lists 15 statements that were false in `v42.0` as worded. They gave a least cost of correcting prices, and did not exclude that the capacity to trade is drawn by lot. Each now says so.
- Edition `v42.2` corrects a theorem of the core text, both parts of which lacked a condition, and a proposition of another work.
- Edition `v43.0` corrects nine numbered statements and four sentences that were false as printed.

All of these had been published before the fault was found.

## One error from beginning to end

This case shows the process at work, and also where it failed. The result is Theorem CC.2 of the [core text](proofs/core-text/), the short form of what we call Law II. All times are in UTC.

What the theorem says, in words: people who know something trade on it, and their orders are mixed with those of people who trade for other reasons, the noise. If the informed can only do a limited amount of unforeseen trading, the public cannot learn everything from the flow of orders. The price then keeps an error, and the theorem gives its least size.

What was wrong: the theorem let the public know something at the start, and did not limit what that could be. The reader gave two cases that meet every printed condition. In the first, the public is told in advance the whole path that the value will take. Then the price is exactly right although nobody trades. The left side of the inequality is zero, and the theorem says that it is larger than a positive number. In the second, the public is told the path of the noise. It can then subtract the noise from the flow of orders and see the value.

What happened:

- 24 December 2026, 20:34. The report of a reader is stored. The reader finds the proof incomplete: the longer theorem to which it points does not treat a public that knows something at the start. The verdict is `pass-with-changes`, record V-02945, which was entered in the ledger the next morning. The reader writes a fuller proof. Another check, which compared the short form with its source, had just found that the two agree (V-02863).
- 20:49. Edition `v41.1` is released. It is the first edition with this theorem, which stands in the *new results* with the fuller proof. The missing condition is not noticed. The record says of the change that it was `not read again`.
- 21:18. Edition `v41.2` is released. The theorem now stands in the core text, in slightly different words, and again with the one-line proof that the reader had found incomplete. The correction was thus lost after half an hour, and the ledger does not say so. Three more editions follow, and `v42.2` on 25 December at 09:33 still has the same words.
- 25 December, 09:47. A session that had neither written nor read the theorem before reads the repaired part. It gives the two cases above. The verdict is `fail`, record V-06664.
- 09:50. The record goes into the [public ledger](verification/ledger/README.md), with a note that three statements are false as printed and that corrections will follow. For half an hour the ledger says that a theorem in the latest edition is false, and the edition still says that it is true.
- 10:21. Edition `v43.0` is released. The theorem now says that the noise must be independent also of what the public knows at the start, and that nobody knows later news. The proof treats a public that knows something at the start. The [release note](releases/RELEASE_NOTES_v43.0.md) names the theorem first among those that were false as printed.

Another theorem with the same gap was found within minutes, and four more statements of the same kind are in the same note. The full theorem in the book had the right conditions all along, so the law itself did not fall.

The other theorem had passed two readings less than half an hour before the fault was found in it (V-05858 and V-05957). Both had read only words that had been changed, as they were asked to. Reading only what changed saves work, and this is what it can miss.

The last record under the name of the theorem, V-07439, says `pass`, but it is no new reading. It states that the correction asked for had been checked by the session that leads the readings, and that a program found the printed words to be the corrected ones. Such records are counted separately [below](#the-ledger). A new check stands under another name, V-07395: a session that was not the author compared the corrected theorem with the full one, and derived one step of the proof again. A reader who looks up only the theorem's own name does not find it.

You can see the records under this name with `python3 -B verification/ledger/ledger.py show core:thm:II`, and compare the text of `v42.2` and `v43.0` in their frozen releases.

## Lean

[Lean](https://lean-lang.org/) is a proof assistant: a programming language in which a theorem and its proof are written so exactly that a small program, the kernel, can check every step. If Lean accepts a proof, the conclusion follows from the assumptions as they are written in Lean. Lean cannot say whether these assumptions describe a market, or whether the statement means the same as the sentence in our text.

### What is there

The folder [`proofs/lean/`](proofs/lean/) has <!--n:lean_files-->136<!--/n--> files with <!--n:lean_lines-->75,918<!--/n--> lines, comments and blank lines included, and <!--n:lean_declarations-->4,132<!--/n--> declarations of a theorem or a lemma. That number is no count of economic results: it includes helper lemmas and numerical cases. The version is Lean 4.36.0, with the matching version of the library Mathlib. A second, small project in [`proofs/lean-from-the-works/`](proofs/lean-from-the-works/) covers parts of two appendices of *How wrong can a price be?*. It is not in these counts, and the automatic checks of the repository do not build it.

### What it covers, and what it does not

Lean covers algebraic steps, inequalities, and models with finitely many states, traders or dates. It does not cover the theorems in continuous time. What it leaves to prose includes the theory of filtering, the calculus of random paths, jump processes, best replies among all possible ways of trading, and the step from a model with short periods to its limit. Where a Lean proof needs such a fact, the fact stands in it as an assumption.

The [bridge from Lean to prose](proofs/LEAN_PROSE_BRIDGE.md) says for each headline claim which part Lean proves and which part stays in prose. Two of its rows, shortened:

| Claim | Proved in Lean | Left in prose |
|---|---|---|
| Entry of several informed traders (FAMA-H009) | With two or more possible entrants, there is exactly one equilibrium in which all enter with the same chance. | The classification of the equilibria in which they do not. |
| Cost of information (FAMA-H001) | The inequality in models with finitely many states, and an example in which a stronger form fails. Two economic premises are assumed. | Everything that belongs to continuous time, and the reasons for applying the inequality there. |

In the bridge 28 of the 112 headline claims have a Lean file and 84 have none. The bridge describes edition `v41.0`. Theorems that were added later are not checked in Lean unless their text says so.

### How Lean itself is checked

- A program, `verification/scan_lean.py`, reads all files without their comments and stops if it finds one of four words: `sorry` and `admit`, which leave a gap in a proof, `axiom`, which declares something true without proof, and `native_decide`, which trusts compiled code. It finds none. The scan searches text and proves nothing by itself.
- On each change of the main branch, [GitHub builds all seven libraries](.github/workflows/verify.yml) and tests that every file was compiled. The [results of these runs](https://github.com/sebthedoc/the-price-of-being-right/actions) are public. A run is cancelled when a newer change arrives while it is under way.
- A full build on 24 December 2026 was followed by a check of the axioms behind every declaration. It found only the three standard ones of Lean: `propext`, `Classical.choice` and `Quot.sound` ([account](proofs/lean/README.md)). The automatic runs repeat such an audit for the parts added in `v38.0`, `v39.0` and `v40.0` only.
- Readers compare Lean statements with the text, since a correct proof of the wrong statement is of no use. The ledger has <!--n:ck_lean-->441<!--/n--> records on Lean, not all of them readings. In one case, record V-01535, a file compiled without complaint and proved facts about a wrong pair of equations. In an example with numbers it gave 0.2925 where the text had 0.5827. The compiler could not see this, and a reader did. The file was changed and read again.

## Computations and certificates

Three kinds of computation have to be kept apart, because they carry different weight.

*Certificates.* A certificate is a computation that gives a bound, not only an approximation. In interval arithmetic each number is replaced by a lower and an upper limit, and each step rounds outward, so that the true value stays between them. Others use exact fractions. A certificate holds for the stated values and ranges, and for nothing else. The step from the market model to the inequality that the program tests is proved in prose, so an error there would not be seen by the program. The arithmetic library and the program itself are trusted too.

*Numerical calculations.* Many tables and examples come from ordinary floating-point arithmetic. They have rounding errors that nobody has bounded. The register calls them numerical, and they are no proofs.

*Checks of examples.* Small programs recompute the numbers printed in a text.

### What has been computed twice

A second run of the same program shows that the result can be reproduced. It does not test the program. Only a second program written in another way does that, and we have few of them.

| What | How it was repeated | What that shows |
|---|---|---|
| Two equilibria of a model with two states (`make verify-fb4`) | A second program in another language, with its own arithmetic and another theorem behind it. The two agree. | An independent check of the numbers |
| A violation of a condition called (G1) (`make verify-g1`) | A second program with another library and another formulation, which takes nothing from the first. It does not repeat one of the bounds. | An independent check of most of the claim |
| The order of six constants, and two certificates on the roots of polynomials ([programs](verification/generators/v520_missing_programs/README.md)) | Second programs, written from the text without reading the first ones and by other methods. Some steps are taken from the text. | An independent check of the numbers |
| Certificate 8.25, in 800 pieces, about 39 hours of processor time | All pieces computed again with the same program. They agree in every field except the time used. For 362 pieces some settings of the program had not been written down, and were inferred from the match. Then a [second program](verification/generators/cert8_25_second/README.md) with another library and other formulas, by an AI that had not read the numerical parts of the first, but had seen the form of its result file and compared a few values. It covers the same interval in 1,600 pieces of its own. | An independent check of the computation. The step from the market model to the inequality is taken from the text by both programs. |
| Certificates 8.22 to 8.24 | Run again from the published copies, with the same values. | They can be reproduced |
| Long numerical runs in `verification/generators/v400_fc_bifurcation/` | Repeated on other machines. They agree apart from run times, the order of lines and last digits. | It can be reproduced; floating point |

Details and exceptions are in [`verification/README.md`](verification/README.md).

### Where computations failed or cannot be repeated

- One certificate was withdrawn in edition `v41.0`. It said that a certain way of trading needs a penalty of at least a certain size. The program had combined the gain of one way of trading with the records left by another, which no trader could produce ([change log](releases/CHANGELOG.md), number 8.101).
- Certificate 8.24 was claimed for too wide a class of ways of trading. A reader found a counterexample, record V-02235. The present text limits the class to those that leave the flow of orders unchanged, and the change log of `v41.0` calls it a new statement.
- The raw data behind the descriptive studies of markets are not distributed, nor are the programs that extracted them. A reader cannot repeat those studies from this repository.
- Some programs need a Mac, since they use a library of that system.

## The ledger

The [ledger](verification/ledger/README.md) is a file to which records are added, one for each check. It says what was checked, when, how, by which model if that was written down, with what verdict, and in which version of the text. The same content stands as a [table](verification/ledger/TABLE.md). Records are not edited afterwards. There has been one exception, on 25 December 2026: one statement in each of thirteen records was reworded, and no verdict was changed ([account](verification/ledger/README.md)). It was begun on 25 December 2026, and <!--n:ck_backfilled-->5,767<!--/n--> of its records were entered afterwards from older reports. That is why so many lack a model: the old reports did not name it, and we do not guess.

### One verification for each result

Each result is to be verified once and not again and again, so that the effort goes where nothing has been checked. An item comes back in three cases: its text or its program changes, a result on which it rests turns out false, or an error is found in it. Where a record has a fingerprint of the statement with its proof, or of the program, the ledger compares it with the text of today and notices a change.

Many records have no fingerprint: <!--n:ck_unmarked-->4,347<!--/n--> of the <!--n:ledger_records-->11,387<!--/n-->, nearly all of them entered from older reports. So for <!--n:ck_state_nowhere-->1,818<!--/n--> items that passed the ledger cannot tell whether the public text still says what was read, and for most of them not even where it stands: <!--n:ck_unmarked_verified-->1,702<!--/n--> have no fingerprint in the records that decide their state, and for another <!--n:ck_private_verified-->116<!--/n--> the only fingerprints are those of working files that are not public, or of a wording that was corrected afterwards. Until 25 December 2026 we counted them as verified. Now they have a state of their own, and <!--n:ledger_verified-->2,810<!--/n--> items count as verified. Of all the gaps in the ledger we regard this as the most serious.

The rule has a price. One reading can be wrong, and a passed item is not read again as a matter of routine. What works against this is that results are read once more when they are used, restated in a chapter or compared with a source. Many errors were found in that way.

### Kinds of check

| Kind | What was done | Records | Of these failed |
|---|---|---:|---:|
| `proof-read` | A proof or a text was read by a session that did not write it. | <!--n:ck_proof_read-->6,759<!--/n--> | <!--n:ck_bad_proof_read-->288<!--/n--> |
| `own-derivation` | The reader derived the result again. | <!--n:ck_own_derivation-->1,168<!--/n--> | <!--n:ck_bad_own_derivation-->49<!--/n--> |
| `source-check` | A sentence was compared with its source, inside or outside the project. | <!--n:ck_source_check-->2,225<!--/n--> | <!--n:ck_bad_source_check-->33<!--/n--> |
| `program-run` | A program was run, or its saved run was entered. | <!--n:ck_program_run-->437<!--/n--> | <!--n:ck_bad_program_run-->8<!--/n--> |
| `numbers` | Printed numbers were computed again or compared. | <!--n:ck_numbers-->352<!--/n--> | <!--n:ck_bad_numbers-->18<!--/n--> |
| `lean` | A Lean file was built, or its statement was compared with the text. | <!--n:ck_lean-->441<!--/n--> | <!--n:ck_bad_lean-->3<!--/n--> |
| `build` | A whole package was built. | <!--n:ck_build-->5<!--/n--> | <!--n:ck_bad_build-->0<!--/n--> |

Not every record is a new check. At least <!--n:ck_follow-->2,802<!--/n--> are follow-ups that say of themselves that nothing was read anew: they record, often by program, that a correction was printed as asked or that a later record covers the item. Another <!--n:ck_saved-->330<!--/n--> enter a saved run of a program or a saved build of a Lean file. Among the items that count as verified, <!--n:ck_only_follow-->222<!--/n--> have only records of these two kinds. So the number of records must not be read as a number of independent readings.

### Where the items stand

| State | Meaning | Items |
|---|---|---:|
| `verified` | The last record of each kind is a pass, or its fault was corrected and read again, and the public text or program that was marked with a fingerprint has not changed. One marked record is enough: another reading of the same item may have no fingerprint. | <!--n:ledger_verified-->2,810<!--/n--> |
| `passed, not tied to the public text` | The same verdicts, but no fingerprint that fits a public text or program. The ledger cannot tell whether what was checked has changed since. | <!--n:ck_state_nowhere-->1,818<!--/n--> |
| `not found in the published text` | A finding about a working text; the published texts were searched and have nothing that corresponds to it. | <!--n:ck_state_not_found_in_the_published_text-->717<!--/n--> |
| `partial` | Only a part was checked. | <!--n:ck_state_partial-->111<!--/n--> |
| `repaired, wording only` | The words were changed as asked. | <!--n:ck_state_repaired_wording_only-->132<!--/n--> |
| `repaired, not read again` | The change is in the text, and nobody has read it. | <!--n:ck_state_repaired_not_read_again-->23<!--/n--> |
| `changed` | The item passed, and its text or program is no longer the same. | <!--n:ck_state_changed-->298<!--/n--> |
| `repair` | A change was asked for and has not been followed up. | <!--n:ck_state_repair-->34<!--/n--> |
| `open` | The fault is still there, or nobody has found out. | <!--n:ck_state_open-->34<!--/n--> |
| `failed` | A bad verdict that has not been followed up. | <!--n:ck_state_failed-->15<!--/n--> |
| `withdrawn` | The item was given up. | <!--n:ck_state_withdrawn-->28<!--/n--> |

What still waits for a reading or a repair is thus in the lines from `partial` to `failed`. The second line waits for something else: somebody has to look for each item in the public texts and compare them. An item without any record is in none of these lines, since the ledger cannot count what nobody has entered.

### What became of the failures

At some time <!--n:ck_failed_items-->382<!--/n--> items had the verdict `fail`. Of these <!--n:ck_failed_verified-->159<!--/n--> count as verified today. For at least <!--n:ck_failed_follow-->67<!--/n--> of these the only later records are follow-ups, which say that the correction was printed and are no new reading. Another <!--n:ck_failed_nowhere-->11<!--/n--> passed later, but the ledger cannot tell whether the public text still says what was read. For <!--n:ck_failed_gone-->180<!--/n--> the published texts have no counterpart. A further <!--n:ck_failed_withdrawn-->10<!--/n--> were withdrawn, and <!--n:ck_failed_rest-->22<!--/n--> are in another state. A failure in the ledger is thus not always an error that was in print. Many concern working texts that were never published, and some records name files that are not public. A reader can see that such a check took place and what it said, but cannot repeat it.

## Sources and earlier work

### Checking citations

The checks of sources, <!--n:ck_source_check-->2,225<!--/n--> records, compare a sentence with the place that it relies on. Some of these places are in published works by others, and some in our own longer texts. For a work by others the reader looks for the figure or the statement at its place, with page or table. A draft and the published article can differ, so the version that was read should be named.

We do not read everything we cite from the first page to the last. For the reviews in this repository some main sources were read whole, and others only in part. We had said that two to eight main sources of each review were read from the first page to the last, and corrected that in edition `v48.0` ([change log](releases/CHANGELOG.md)). The other works were read at the passages that carry the claim, and some only in an abstract or a summary. Many works of Chapter 5 are cited from their abstracts. Where we found no open version of a work, we have not read it.

Readers do find wrong citations. Five of our sentences gave a result to an article of Kyle and Obizhaeva from 2016. The figures were right, but the article does not contain them: they stand in a draft of 2019 by the same authors. The same reading found two other works named for things that they do not say. The verdict was `fail`, record V-07865, and edition `v44.0` corrects all of these places.

### Looking for earlier work

AI sessions search for earlier versions of our results by topic, by author and by the names that the field might use. In the chapters each claim has a mark: known, with the source, ours, with the place where it is shown, or open.

We do not write that something is the first of its kind. We write that we did not find it in print. That means: not in the works that we could read, in searches that were short and by topic. A result can be old and stand under another name in a field that we did not think of. If you know an earlier source, [tell us](CONTRIBUTING.md).

Cases in which an earlier source was found and the text was changed:

- The project began with a gap in a well-known argument: that the errors of many investors cancel out. We learned later that Jack Treynor had seen the gap in 1987. Edition `v50.1` credits him, and [Chapter 4](monograph/what-keeps-right/README.md) now says that the gap is not our discovery.
- A section of the book on what is new understated a theorem of Gorbunov and Pinsker from 1974. A reader who opened the Russian original found this (record V-01688), and the wording was changed.
- A bound on what a trader can hide was close to a theorem of Eduardo Faingold from 2020. The reader of a working text asked that it name this theorem and say what is new beside it (record V-02321). This was changed before publication.
- Edition `v50.1` also changed two elementary facts in Chapter 4 from ours to known.

## Evidence from markets

The results are theorems and calculations in models. Whether real prices behave like that is another question, and here the project is weakest: none of what we add has passed a test on market data ([contents of the monograph](monograph/README.md)).

### Predictions written down beforehand

A prediction is worth more if it was fixed before anybody looked at the answer. Some of ours were written down, with the outcome that would count against them, and then held against published figures.

- *How fast visible gaps close.* We predicted how the speed at which a gap closes depends on its size if correctors pay a fixed amount each year. The figures came from a published table on closed-end funds. The prediction was refuted: the measured response was 1.41, with a standard error of 0.16, where the prediction said less than one half. Record V-00044 gives the verdict `fail`. The session that judged the outcome had written the prediction, but had not collected the figures. The account is in [*How long can a mistake last that everybody sees?*](monograph/how-long/background/how-long-can-a-mistake-last.pdf).
- *Large moves that come back.* An idea about sudden moves predicted that the reversal over three to five years follows returns made during the day. In a published study it follows returns made at night, where there is a reversal at all; with weights by the size of the firm there is none. The record counts this prediction as failed, and gives the whole check the verdict `partial` (V-00018). The idea was dropped, as [*Prices that move without a reason*](monograph/fast-moves/background/prices-that-move-without-a-reason.pdf) says in its Section 10.
- On 24 December 2026, before we looked up any figure, we wrote down that the error grows with the cost of correcting it with a power between 0 and 1, and what would count against us. We asked for four published episodes and could read three, too few to pass by our own rule. In the only one that touches hidden errors, larger price steps for small American firms from 2016, the spread, which small orders pay, became wider and yet prices moved less at earnings news. If that move stands for our error, the power is -0.23 with a standard error of 0.11 (Lee and Watts, working paper of 2018; our conversion), where we had predicted one third. That is only just more than two standard errors below zero, and by our own rule it counts against us. It does not refute the laws, since no study gives the whole cost of correcting. We remembered the direction of the finding when we wrote the prediction, and did not bend the prediction to it.

The first two belong to nine sets. The files of all nine have been [public](verification/predictions/README.md) since 25 December 2026, unchanged, each with its fingerprint, its time and what came of it. Most of the predictions failed or could not be decided. Three more sets are described there without their files: one failed as a test, and two could not be tested. The predictions made for the chapters come out in the folder of each chapter, and their fingerprints stand on the page of the nine sets. We cannot promise that the list is complete.

The times do not prove to an outsider that the predictions came first. They are those of our own computer and of a history that is not public, and the files were published after the outcomes were known. In five of the nine sets even our own history does not show the order: in four it stored prediction and outcome together, and in one the outcome was known before the prediction was stored. Better evidence is a fingerprint that is published before the search begins. The [first](verification/predictions/README.md#predictions-whose-fingerprint-came-out-before-the-search) of that kind came out on 25 December 2026, for new predictions. The second file mostly sharpens earlier predictions, for which studies had been searched before. For most of the new ones a writer had already made other searches, for theories, or on the same subject or one close to it, and that page lists them. That the searches ordered to test them had not begun still rests on our word.

### Comparisons made afterwards

Our rule for the size of an error was held against ten published cases. We first called the outcome a failure. Edition `v50.1` corrects that: three of the ten could not test the rule, and the other seven could not tell it from a plainer one. These seven were singled out only after the results were known, so they are no test in the strict sense ([change log](releases/CHANGELOG.md), `v50.1`).

The book also has descriptive studies of two prediction markets and of shareholder reports from fund companies. They test no theorem. The study of funds misses a standard of quality set for it: 90.32 per cent of its rows could be linked to a benchmark, where 95 was asked for ([account](proofs/README.md)).

### Held against what others have measured

We measure nothing here ourselves. We hold the results of ours that matter most in Chapters 2 to 14, and the accounts of others that we order there, against what other people have published. Before the search we wrote down for each what one would see if it holds and what one would see if it does not, or that nothing could be seen. Where something could be seen we also wrote down, with one exception among our own results, what rival accounts expect. Then we searched, also for the contrary. A study is said to be in line with a result only if a rival account would have led one to expect something else.

So far this covers <!--n:ev_chapters-->13<!--/n--> chapters and <!--n:ev_different_studies-->428<!--/n--> different studies, on our results and on the accounts of others together. Most were read only in part, and some only in the abstract. We have <!--n:ev_own_results-->63<!--/n--> results of our own in it. The verdict on each, from all the studies together:

| Verdict | Our results |
|---|---:|
| The studies speak against it | <!--n:ev_own_against-->12<!--/n--> |
| They are mixed | <!--n:ev_own_mixed-->18<!--/n--> |
| They cannot tell | <!--n:ev_own_cannot-->17<!--/n--> |
| They are in line with it | <!--n:ev_own_supports-->0<!--/n--> |
| We found no study | <!--n:ev_own_none-->1<!--/n--> |
| It cannot be observed | <!--n:ev_own_nothing-->15<!--/n--> |

So for none of our results are the studies, taken together, on its side. No proof is refuted by this, since a proof says only what follows from its assumptions. But several expectations about real markets did badly, and each chapter says which. The whole list, the unwelcome first, is on the page [Held against published studies](monograph/EVIDENCE.md).

All verdicts were given by AI, and no human referee has checked them. A second AI, another session of the same model, which had not searched, went through them and opened the studies behind those that matter most. Not every study was opened twice. The verdicts here are those on our <!--n:ev_own_results-->63<!--/n--> results and those on each single study held against them, <!--n:ev_read-->454<!--/n--> in all. This second reading and the looks that followed it changed <!--n:ev_changed-->46<!--/n--> of these: <!--n:ev_changed_whole-->6<!--/n--> on whole results and <!--n:ev_changed_studies-->40<!--/n--> on single studies. <!--n:ev_kinder-->40<!--/n--> of the <!--n:ev_changed-->46<!--/n--> became kinder to us, among them <!--n:ev_kinder_whole-->6<!--/n--> of those on whole results. Most often the reason was that the study did not meet a condition written down beforehand. A reader should know that the corrections went mostly one way. The page with the list counts the kinds of reason, and says how these changes were checked again. Three further changes, all kinder to us, were taken back when the pages were opened again; they are not in this count.

The predictions do not prove their own age. Their fingerprints were made public only after the main searches had been made and first verdicts had been written for all <!--n:ev_chapters-->13<!--/n--> chapters, so an outsider must take our word that they were written first. Nor are they blind. They were written by an AI that knew the field from its training and had read the chapters, which name many studies. A finding that was known when the result was made is no test of it, and the page with the list says how many these are. For new predictions we have set the rule that the fingerprint is public before the search begins.

## How the texts are checked

A correct theorem can be told wrongly. The chapters are therefore checked as texts too.

- *Comparison with the proofs.* A reader sets each sentence about a result beside the full statement and asks whether a condition was lost. Many of the corrections in the release notes come from this.
- *Cold reading.* A session that has not seen the text reads it from beginning to end before it opens anything else, as a demanding teacher would read a thesis. Is the question clear? Are the concepts of the field defined and used rightly? Is the literature placed fairly? Where would one object? Edition `v51.2` has a new first chapter because the earlier version did not say what a right price is.
- *Every written chapter* has been read by at least one AI other than its writer ([contents of the monograph](monograph/README.md)). Older background texts have a more uneven history, which the ledger shows as far as it is known.

Programs check what does not need judgement:

- `verification/check_docs.py` follows the links between the files of the repository, and searches the public files for traces of private folders. It does not test links to other web sites, or to a place within a page.
- `verification/readme_figures.py` counts the figures on the front page and on this page from the files, and stops if a printed figure differs. Pages of a PDF are counted and tied to the fingerprint of that PDF.
- `verification/site_pages.py` makes the pages of the chapters and this page from their one source. It checks that the list of sections agrees with the text, and that a DOI on the page of a chapter stands in the list of sources of that chapter.
- `SHA256SUMS` has the fingerprint of most of the files, so that a changed or damaged one is noticed.

These programs say nothing about whether a statement is true.

## Assessments of the whole by AI models

On 24 December 2026 AI models were asked to assess the whole work. There are nine such assessments, in three rounds of three: one of edition `v40.0` and two of `v40.1`. No later edition has been assessed as a whole, so they say nothing about the new monograph in fourteen chapters, the companion works or the later corrections.

The models are recorded as Astra (run in Codex, version not recorded), Carbon (`gemini-4-carbon-high`) and Fable (Claude Fable 5.2). These three names also stand among the models used to build the book, so the assessors were not outsiders. In two rounds they were given the source text, and in the third the full repository. The assessments are called blind, which here means that the assessors were to judge without the opinions of others. In the third round the repository that they were given had the earlier assessments in one of its folders. Fable writes that it read no earlier review, and we have no such statement recorded for the other two. The prompt is public, for the [first round](releases/evaluations/REVIEW_PROMPTS_V400.md) and for the [third](https://sebthedoc.github.io/the-price-of-being-right/reviews.html), with the same words. The page of the third round says that the second was given the same prompt. It asked about quality, significance and novelty, and it told the models not to count the lack of human review against the work. A reader should know that when reading the verdicts.

What they said in the third round. The words in quotation marks are theirs:

| Model | In favour | Against |
|---|---|---|
| [Astra](releases/evaluations/v401-fullrepo-eval/astra_eval.md) | "a substantial contribution to the theory of price discovery" | "The descriptive studies do not establish how close actual markets run to their floors." |
| [Carbon](releases/evaluations/v401-fullrepo-eval/carbon_eval.md) | "substantial, rigorous, and unusually self-auditing" | 89 of the 133 Lean files were used by no claim in the register |
| [Fable](releases/evaluations/v401-fullrepo-eval/fable_eval.md) | "Across roughly sixty theorems whose proofs were re-derived, no mathematical error was found" | "It does not contain a deep theorem, and the four "laws" in its title are weaker than the word suggests." |

Fable gave the only marks: about 7.5 of 10 for rigour and about 5.5 of 10 for significance. It also called Lean "modest evidence" and said that a good share of the lines is of low value. Astra wrote that it had not verified every proof, rebuilt Lean or run all certificates.

The sentence that no mathematical error was found has to be read together with what came next. Edition `v41.0`, published the same day, lists false or incomplete sentences in `v40.1` and withdraws a certificate. The assessments had missed them. A favourable assessment by a model is weak evidence that a long text is free of errors.

The full texts of all nine are in [`releases/evaluations/`](releases/evaluations/README.md). Reports on earlier drafts were taken out of that folder as obsolete and remain in the history of the repository.

## How an edition is published

The texts change all the time, and an edition is a frozen copy with a number. Several can appear on one day. These are the main steps before an edition is published, and the [checklist of a release](releases/HOW_TO_RELEASE.md) has them in full. It was written down on 25 December 2026, after edition `v51.2`. Before that, the steps were done with private scripts, and not every step was done each time.

1. The corrections and new texts are collected. A change of substance is read by a session that did not write it. As the case above shows, this has not always been done in time.
2. The PDFs are built, and the figures on the pages are counted anew.
3. The quick checks are run on a fresh copy: the registers of claims, some exact calculations, links, figures, traces of private folders, checksums, the form of the ledger, the scan of Lean, and a comparison of the files with those of the edition before. One public program, [`check_release.py`](verification/check_release.py), runs them together in about half a minute.
4. The release note is written. It says what is new and what was false as printed.
5. The edition is published on GitHub with its files, and archived at Zenodo with a DOI of its own. The time of release is given in UTC.

After each change of the main branch GitHub runs most of these checks and the Lean build again, on its own machines ([list](.github/workflows/verify.yml)). These runs come after publication and not before it. Since 25 December 2026 they also compare the files with their checksums and test the form of the ledger. They do not run the long certificates.

These checks test the package. They are no verification of the results, and passing them does not make a theorem true.

An edition is not changed afterwards. An error found later is corrected in a later edition, and the [change log](releases/CHANGELOG.md) says what was wrong. Whoever cites a result should therefore cite the edition, and look in the newer notes before building on it. Withdrawn results are named in the change log and stay in the old editions. Files that have moved can be found through the page of [old addresses](releases/OLD_ADDRESSES.md). The version on arXiv is `v40.1`, and it does not have the later corrections.

## What is not done and what can go wrong

- *No human referee.* No independent person has examined the proofs. Against this we can only make examination easy and invite it.
- *Shared blind spots.* Writers and readers are mostly models of one family. Own derivations, counterexamples, programs and Lean help, but they were made by such models too. Only <!--n:ck_others-->84<!--/n--> records name a reader from another family. More readings by other models, and by people, would be worth more than further readings by the same one.
- *Most of the theory is not in Lean.* The theorems in continuous time, which are the heart of it, rest on prose.
- *A pass can be wrong.* Statements that had been read were later found to be false. More such errors are probably still there.
- *Speed.* Editions follow each other within hours. That shortens the life of a known error, and it lets new ones out. The false theorem told above stood in five editions, for thirteen and a half hours.
- *Incomplete records.* Many old records lack the model, the exact version or both. Some checks may never have been entered, and some records point to files that are not public.
- *The project judges itself.* The ledger, the choice of what to check and this page are the work of the same system. We print the bad verdicts, but nobody from outside has audited whether the record is complete.
- *Few independent programs.* Most computations have been repeated with the same program, if at all. Where there is a second one, an AI wrote it, as it wrote the first.
- *Models are not markets.* Even a proof without a fault says only what follows from its assumptions.
- *Reading of sources is uneven.* Some works are known to us only from an abstract, and our searches for earlier work are not exhaustive.

## How to check it yourself

You need no permission. If an AI does the work, let it read the files in a copy of the repository. Uploading one PDF to a chat window mostly gives a reading of the introduction. A good start for an AI is [`llms.txt`](llms.txt).

### In ten minutes

Choose one theorem in a field that you know. Read its conditions and look for a case that meets them all and breaks the conclusion. Most of our errors were of this kind, and finding one needs no program. Then look the theorem up in the [table of the ledger](verification/ledger/TABLE.md).

### In half an hour

These commands need Git, `make` and Python 3.12 or later. The download is a few hundred megabytes.

```sh
git clone https://github.com/sebthedoc/the-price-of-being-right
cd the-price-of-being-right
python3 -m venv .venv
.venv/bin/pip install -r verification/requirements.txt
make verify-fast PYTHON="$PWD/.venv/bin/python -B"
make verify-docs
make verify-lean-scan
shasum -a 256 -c SHA256SUMS
python3 -B verification/ledger/ledger.py validate
python3 -B verification/ledger/ledger.py show core:thm:II
```

The last command shows the records under the name of the theorem told above. The next two run two certificates that have a second program. They take some minutes, and the first needs a C++ compiler.

```sh
make verify-fb4 PYTHON="$PWD/.venv/bin/python -B"
make verify-g1 PYTHON="$PWD/.venv/bin/python -B"
```

### In an afternoon

- Build the Lean files with `make verify-lean`. This needs [Lean's installer](https://lean-lang.org/install/) and downloads a large library. Then take one row of the [bridge](proofs/LEAN_PROSE_BRIDGE.md) and compare the Lean statement with the theorem in the text.
- Run the shorter certificates with `make verify-certs`.
- Take one chapter, choose ten sentences that cite a work, and compare them with the work.

### In several days

- Derive one of the main theorems in continuous time without looking at our proof, and compare.
- Write a second program for a certificate that has only one, for example one of 8.22 to 8.24.
- Run all 800 pieces of Certificate 8.25 again with `make verify-cert525-full JOBS=6`. It takes about 39 hours of processor time. The second program covers the same interval in about one hour of processor time, with `make verify-cert825-second JOBS=6`.
- Search for earlier work on one result, in a field that we may have overlooked.

### If you find something

Say which edition and which statement you mean, and what is wrong, missing or already known. An [issue](https://github.com/sebthedoc/the-price-of-being-right/issues) is enough. The page on [how to take part](CONTRIBUTING.md) has the other ways, and ready tasks for people and for AI agents. A new or changed result is verified, and the verdict goes into the ledger, also when it is bad.
