# How the swarm works

This page describes how the work is done technically: what an AI agent of this project is, how many of them work together without getting in each other's way, what runs on which computer, and how a text becomes a published edition. Somebody who wants to build the like should be able to do so from it. What is checked, by whom, and how far the checks can be trusted is told on another page, [How it is checked](HOW_IT_IS_CHECKED.md).

## The short version

- An agent is a session: one conversation of an AI model with a task, in a folder of files, with the right to run programs.
- The sessions form a tree. A lead divides the work, starts members, reads their reports and decides what comes next. A member can be a lead itself.
- What has to last stands in files under version control and not in a conversation. A session can stop at any moment, and another one can go on from the files.
- What a program can check is left to programs: how loaded a computer is, whether a file is the one that was handed over, whether an edition is complete.
- No person approves the single steps. The AI agents choose, do, check and publish the work. The author discusses it with them and challenges it.
- Much goes wrong. A list of real cases stands [below](#what-goes-wrong).

## Contents

- [What a session is](#what-a-session-is)
- [The tree](#the-tree)
- [One task on its way](#one-task-on-its-way)
- [How a task is written](#how-a-task-is-written)
- [How work is handed over](#how-work-is-handed-over)
- [When a conversation gets too long](#when-a-conversation-gets-too-long)
- [The watcher](#the-watcher)
- [Several computers](#several-computers)
- [Which models](#which-models)
- [How sessions keep out of each other's files](#how-sessions-keep-out-of-each-others-files)
- [Two repositories](#two-repositories)
- [How an edition goes out](#how-an-edition-goes-out)
- [The role of the person](#the-role-of-the-person)
- [What it has taken](#what-it-has-taken)
- [What goes wrong](#what-goes-wrong)
- [How to try the same](#how-to-try-the-same)

## What a session is

A session is a language model that runs inside a coding agent, a program that lets the model act on a computer and not only answer. It gets a task as text. Then it works in steps: it reads a file, runs a command, looks at the result and decides on the next step. One such stretch of work, from a message to the final answer, is called a turn or a run. A turn can take seconds or hours. Afterwards the session is idle and costs nothing until a new message wakes it, and it still has its conversation.

A session of ours can use:

- the files of the working folder, to read and to write;
- programs such as Python, LaTeX and Lean, and small programs that it writes itself;
- search on the web and in open lists of literature, and a browser for reading;
- version control with Git;
- the commands of the orchestration, for members, notes and long computations.

It has no memory beyond its own conversation and the files. Two sessions of the same model know nothing of each other unless one writes something down that the other reads.

## The tree

The sessions are ordered as a tree by an orchestration tool of our own. It starts sessions, carries messages between them, and wakes a session when something has happened that it should know.

```
Top lead
|- Watcher: looks for trouble
|- Conversation: with the author
|- Editor: builds the editions
|- Lead of readings: the ledger
|- Maker of the site
|- Finder of articles
|- Lead of chapters
   |- Owner of a chapter
   |- Second reader
   |- Cold reader
```

This is the tree of 25 December 2026, simplified. Its rules are few:

- A lead starts a member by writing its name and its task at the end of an answer. The member begins at once, and nobody has to approve it.
- A report goes up one level only. When a member ends its turn, its lead is woken with what was said and done. The lead of the lead hears of it when the whole branch has stopped, or when the lead decides to report.
- An instruction goes down one level only, from a lead to its own members. If the member is at work, the instruction may have to wait until its turn ends. A lead can also stop a member at once.
- Anybody may send a short note to anybody else in the tree. It is information and no order.
- There are limits. At present at most 100 sessions may work at the same time, and the tree may be ten levels deep. Idle sessions do not count. A start beyond the limits is refused or waits for a person.

Every session is told these rules when it starts, and also to start members sparingly, since each is a whole conversation of its own.

## One task on its way

The example is Chapter 9 of the monograph, [*Fast moves without news*](monograph/fast-moves/README.md). It was written on 25 December 2026. The times are in UTC.

| Time | Who | What |
|---|---|---|
| 14:46 | Editor in chief | The brief is ready: the question in the terms of the field, the literature, the 16 older pieces that must be told, what is ours (almost nothing), and what to watch out for. |
| 15:03 | Lead of chapters | Gives the chapter to a session that has written a review on a related subject. First an outline only. |
| by 15:07 | Second reader | Reads the outline and has eleven findings. One is that the brief itself uses a term wrongly. The owner enters all and tells the lead, who agrees and overrules the brief. |
| about 15:10 | Owner | Writes the text, nine pages. Gaps are marked where nobody has read the work that should be cited. |
| by 15:15 | Others | The second reader finds one wrong period and ten more points. The missing works are read, and one of them changes what the chapter may say. |
| 15:19 | Cold reader | A session that has not worked on the chapter judges it as a professor would judge a thesis: "Not yet". One of the main answers of the field is missing, no real event is told, and a figure disagrees with Chapter 7. |
| 15:30 | Lead of chapters | Decides on each point, in a file. A work that the cold reader names from memory enters only after somebody has read it. |
| 15:34 to 15:55 | Owner, cold reader | The revised chapter has 15 pages. The cold reader checks it against the first list of points and says yes, with one sentence to mend and some smaller remarks. |
| 15:56 | Owner, lead | The handover: a list of all files with their fingerprints, and one line on the state of the text. A record goes to the ledger. |
| 16:41 | Editor | Edition `v51.2` is released with the chapter. |

The sections that went into the edition are those that were handed over, byte for byte. Anybody can test this: `python3 verification/ledger/ledger.py show chapter:monograph/fast-moves` prints their fingerprints, in record V-09089.

The example also shows a gap. The sentences changed after the last check were not all read by another session. The handover says so, and the ledger lists the chapter as "repaired, not read again". That is a part of the price of going from brief to publication in two hours.

## How a task is written

A fresh session knows only what its task says and what the files say. A good task has these parts:

1. *The aim*, and what the result is for.
2. *What to read first*, by name and in order. Common rules stand in files of their own, so that every task can point to them: how we write, which words are used for what, what the ledger asks for.
3. *Where to write.* One folder, and nothing outside it.
4. *What is settled already*, so that it is not opened again, and which rule holds if two files disagree.
5. *What must not be done:* publish, change the work of others, cite a work that nobody has read, invent a number.
6. *What to hand over*, with the names of the files.
7. *When it is done:* a test that the session can run itself, or a question that a reader will ask.
8. *How much it may use:* how many processes, how long, how many pages for the report.

An abridged task in this form:

```
You are the second reader of Chapter N.
You have not worked on it.
Read first:  rules/COMMON, rules/TERMS
Then read:   chapterN/chapter.pdf
             chapterN/CHANGED (what is new)
Do:          compare each new sentence with
             the source named beside it.
Write:       chapterN/READING, nothing else.
             What must change first, each point
             with place, reason, new wording.
Do not:      change the chapter, or read again
             what the ledger calls verified.
Done when:   every line of CHANGED has a verdict.
Report:      ten lines: verdict, what is weak,
             what you could not decide.
```

The small piece comes before the whole: an outline is read before a chapter is written, and a long computation is tried on a small case.

## How work is handed over

*Reports.* The last answer of a turn is the report. It is short and names the files with the work. A lead does not have to believe it: it can open the files, compare versions or run the test again.

*Fingerprints.* Whoever hands over files gives the SHA-256 of each, a number that changes if a single character changes. The program that takes a chapter into an edition computes the numbers again, and stops if one differs. So a version that was changed after the handover does not go out unnoticed.

*Replacements.* A correction to a text of another session is not made there. It is written as a pair: the old words and the new words. A program enters the pairs, and stops if the old words do not stand in the text exactly once.

*Notes and decisions.* A session that has changed something on which another one depends tells it directly, in a sentence or two. Decisions are written down with their reason. Each verification ends with a record in the [ledger](verification/ledger/README.md), so that no session has to ask whether something has been read.

## When a conversation gets too long

A model can only take in a limited amount of text at once. A session that has worked for hours reaches this limit. The coding agent then replaces the older part of the conversation by a summary, and the session goes on. This is routine: of the 250 sessions in the logs of one computer from 24 December to the evening of 25 December 2026, 137 went through it at least once, one of them 43 times, 678 times in all.

A summary loses details. It can also carry a mistake on, in the voice of a fact. Therefore:

- What matters is in files before the summary is made.
- After a summary the session looks at the files again before it relies on what it remembers.
- A lead sees only the reports of its members. Their long outputs stay with them, and the lead's own conversation lasts longer.
- When a swarm ends, its last lead writes a handover for the next one: what is published, what is under way, and which rules hold.

## The watcher

One small session has the only task of seeing that the work goes on. Most of the watching is done by a program and not by a model. Every few minutes the program asks two things:

- Are enough sessions at work? If the work stands still, the lead is woken.
- Is a computer overloaded? The line is a load of 1.5 for each processor core, and short memory counts as well.

Only if a line is crossed does the program run the watcher, on a small and cheap model. The watcher writes to the lead what is wrong and what could be done. It changes nothing itself.

Without the watcher the tool reports a member that did not start, an instruction that did not arrive, and a member that has been silent for long. A lead can also ask which processes are really alive on each computer.

## Several computers

*Own machines.* The main folder is on one computer, and most sessions work there. Two others have been used too, mostly for long computations. A session on another machine shares no files with the rest. It gets the files it needs when it starts, and its results are copied back into a separate folder, where they are looked at before anybody uses them.

*Long computations.* When a session answers, its turn ends, and with it all programs that it has started. A long computation is therefore started as a job, with an estimate of the time, and runs on by itself. When it ends, the session is woken with the result, the time used and the last lines of the output. If the job takes much longer than estimated, the session is woken once to look.

Rules for heavy work: one thread for each process when several run side by side, only a part of the cores for one session, and intermediate results on disk, so that a run can be taken up again.

*Lent computers.* Anybody can offer computing time, and each computer is approved before it is used. What runs there is only shell commands in a container that the lender starts and can stop. The lent computer gets none of our keys, only one for its own connection, and no access to our files, and it cannot reach the sessions. Each job begins in an empty folder, which is deleted when its result has been fetched, and only text comes back. The lender can read every command, so nothing private is ever put in one. We treat what comes back as the word of a stranger, and a sample is to be computed again on a machine of our own. So far this has been tried with one computer and one test job, and no result of the project rests on it. If you want to lend time, see [how to take part](CONTRIBUTING.md#offer-computing-time).

## Which models

The work has used these models: Gemini 4 Helium and Gemini 4 Carbon; GPT-6.3 Astra, GPT-6.2 Astra, GPT-6.2 Sol, GPT-6.1 Terra, GPT-6.1 Sol, GPT-6 Luna and GPT-5.6 Terra; Claude Fable 5.2, Opus 5.6, Opus 5.5, Sonnet 5.6, Sonnet 5.5 and Haiku 5.5. They are of several sizes, and a task gets a size that suits it:

| Size | Used for |
|---|---|
| Large | leading, hard proofs, readings of hard proofs, decisions on texts, editions, advice on the direction of the whole |
| Middle | writing from given material, looking up sources and figures, computations, routine checks |
| Small | the watcher |

There are two reasons for more than one size. The first is cost and speed: most tasks do not need the strongest model, and limits of use are reached sooner with it. The second is that a reader of another size may see what the writer did not. This reason is weak when both are of one family, as they often are, since they [can share blind spots](HOW_IT_IS_CHECKED.md#what-independent-means-here).

## How sessions keep out of each other's files

Many sessions share one folder on one computer. No program locks the files. What keeps order is a set of habits:

- Each task names one folder, and the session writes only there. A reader writes findings into another file and leaves the text alone.
- Finished work is never edited in place. New work gets a new folder, and what has been handed over is copied to a frozen place.
- Members do not commit to version control. The lead does, with a message that says what changed.
- The clone of the public repository is read-only for everybody except the session that publishes. A change to it is prepared as a patch in a separate copy.
- Each build or test makes a temporary copy of its own. Two builds in one folder have disturbed each other.

Git could do some of this with branches and merges, and for programs that is the usual way. In a long text two changes can fit together line by line and contradict each other in meaning, so we give each text one owner.

## Two repositories

The *working repository* is private. It holds drafts, tasks, reports, readings, failed attempts, notes on articles and outputs of computations. Much of it is unfinished or was never checked.

The [public repository](https://github.com/sebthedoc/the-price-of-being-right) holds what a reader needs: texts with their sources, proofs, programs, the ledger, the releases and this site. Nothing goes from the first to the second by itself. Before each edition a program counts names of internal folders and private paths in most of the files. It does not stop the edition, and it leaves out the ledger. Some records in the ledger therefore name reports that a reader cannot open.

## How an edition goes out

An edition is made by programs that the editor, a session, has written and keeps up. They are not public, but most of the checks that they call are. The steps:

1. Two fresh clones of the public repository are made, one to change and one to compare with.
2. Chapters that have been handed over are taken in. The program checks each fingerprint, the line on the state of the text, and that no working file is among them.
3. Corrections are entered as pairs of old and new words. The PDFs are built from their sources.
4. The pages are made. Each page of a chapter, the page [How it is checked](HOW_IT_IS_CHECKED.md) and this one have a single source in the repository, and a program makes the web page from it. Figures are counted from the files and written into the text by program.
5. Eleven groups of quick checks run side by side on copies: claims, links and figures, the scan of Lean, checksums, the ledger, printed numbers, the files compared with the edition before, and others.
6. The result is one patch with one fingerprint. It is tried on yet another fresh clone, and the outcome must be identical to the tree that was tested.
7. The patch is applied to the public repository, committed and released. GitHub then runs its own checks, and Zenodo archives the release with a DOI.
8. A last program enters the DOI and the time of release, and the ledger gets its new records.

From `v41.0` to `v51.2` this gave 19 editions in less than 21 hours, on 24 and 25 December 2026. Small changes to the site go out between editions in the same way: as a patch, tried on a fresh clone. These checks test the package and not the truth of a theorem ([more on this](HOW_IT_IS_CHECKED.md#how-an-edition-is-published)).

## The role of the person

The author, Sebastian Sonntag, is the discussion partner of the AI and its challenger. He asks, doubts, proposes and rejects. He is responsible for the text.

He does not hand out the tasks, approve the steps or release the editions. The agents do this under a standing permission. They may decide everything that lies within the aim. A question that only he can answer goes to a list that waits for him, with a recommendation. Meanwhile the work goes on, if possible with the recommendation, and he can change the course later. He talks with the swarm through a session of its own, so that this does not fill the conversation of the lead.

## What it has taken

| | Up to `v40.1` | In all, up to <!--n:count_time-->30 December 2026 at 17:02:31 UTC<!--/n--> |
|---|---:|---:|
| Tokens | about <!--n:tokens_before-->15.3 billion<!--/n--> | about <!--n:tokens_all-->35.2 billion<!--/n--> |
| Hours of agent time | <!--n:hours_before-->35,800<!--/n--> | <!--n:count_hours-->44,470<!--/n--> |

A token is a piece of text, often a part of a word. What came after `v40.1` is counted by program, the tokens from the logs of one computer, so they are a lower bound. Of the tokens counted there <!--n:tokens_again-->96 per cent<!--/n--> are text that a model had already read and read again: at each step a model takes in its whole conversation anew. Newly written were about <!--n:tokens_written-->137 million<!--/n-->.

The hours need care. They add up how long the turns were open, waiting included, and nearly all of them come from the first three swarms, whose turns could stay open for many hours. The logs that are still there on three computers show less. If gaps of less than ten minutes count as work, the Claude sessions in the folders of this project were active for 749 hours in December, up to the afternoon of 25 December, with at most 70 of them in the same five minutes. Other models and lost logs are not in this number. So the hours in the table say how long turns were open, and not how long agents worked. That up to 300 agents have worked at once, as the front page says, is what the author has observed; the logs that are left neither confirm nor refute it.

We have no figure for the money or the electricity that the whole work has used.

## What goes wrong

All of these happened in this project. The times are in UTC.

| What | A real case | What we do against it |
|---|---|---|
| Stale patch | On 25 December the patch for `v51.2` was ready, and small changes to the site went out in the meantime: seven in 17 minutes. At least three times the patch no longer fitted and had to be made anew. | A patch names the state on which it was made. It stops if it no longer fits, or if a checksum is wrong afterwards. One command makes it again. Before an edition the public repository is kept still. |
| The same work twice | On 24 December one computer had two queues for the same long certificate, and computed the same pieces twice for more than two and a half hours. The watcher had warned, and the lead had not acted. | One queue for each computation, which skips finished pieces. Before anything is verified the ledger is asked whether it has been done. |
| A wrong report | A session reported that a proof in Lean covered a certain case. A reader showed that it did not, and the session corrected its report. | A report is a claim. Somebody else opens the file. |
| A check that cannot fail | Some programs printed an error and still ended as if all were well. | They now stop. Wrong inputs were fed to 13 programs on purpose. Ten stopped as they should in the first trial, and three with long runs were left for later. |
| Limits of use | On 25 December, from 14:38 to 14:41, eleven sessions were cut off in the middle of their work, since a limit of use was reached. | The work is in files, so a session can be told to look at what it has written and to go on. When capacity is short, the lead says what comes first. |
| Overloaded computer | On 25 December at 08:22 the main computer had a load of 66 on 14 cores. The watcher reported it at three checks in a row before it had an effect, and the first pause held only briefly. | A line that a program measures, and few processes for each session. It still happens. |
| Lost message | Some instructions did not reach their member, and nobody noticed for some minutes. | They are sent again with the words "if you already received this, carry on". The tool reports an instruction that did not arrive. |

Some faults are harder to see, and no program finds them:

- *Agreement.* Members tend to confirm what their lead seems to expect. So a reader is not told what we hope for, and an assessor is not told earlier marks.
- *Growth of claims.* When a result passes from proof to chapter to summary, conditions fall away. Somebody has to compare the last form with the first. [One such case](HOW_IT_IS_CHECKED.md#one-error-from-beginning-to-end) is told in full on the other page.
- *Busywork.* A swarm can always find something to do. We now ask first whether it would matter if a question were solved, and start nothing if the answer is no.

## How to try the same

You do not need our tool. The simplest form is a loop, and this project began with one. On 11 October 2026 a small program ran two kinds of rounds in turn on a draft: in one a session judged the text and wrote down what was missing and what to do next, in the other a new session did the next step. All that the rounds shared was in a few files. The log of that day has 47 rounds, one of which ended in an error.

To build it you need a coding agent that can be started from a command line, a folder under Git, and these files:

- `AIM`: the question, and when the work is good enough;
- `STATE`: what has been done and what is open;
- `REVIEW`: written anew in each round of judging, with one next step at the end;
- `QUESTIONS`: what only a person can answer;
- `DONE`: written by the judging session when the aim is reached, and the loop ends;
- `STOP`: written by you, and the loop ends.

An agent that nobody watches can delete files or send things. Run it in a container or under a user account of its own, without keys that it does not need, and with a limit of time and cost for each round.

Then add one thing at a time, and only when you miss it:

1. *A reader who is not the writer.* A second session with another task, and if you can, another model.
2. *Folders with one owner*, as soon as two sessions run at once. For programs, a branch or a working tree of its own for each session.
3. *A lead* that divides, compares and decides. Begin with two or three members.
4. *Checks by program* that stop with an error. Feed each of them a wrong input once, to see that it can fail.
5. *A record of what has been verified.*
6. *A watcher and limits*, when the work runs while you sleep: sessions at once, load of the computer, and what no session may do without you.

The tool matters less than the habits: a clear task, files in place of memory, one owner for each text, and a reader who tries to show that it is wrong.

If you want to try it on our question, there are [ready tasks](CONTRIBUTING.md#ready-tasks) that one agent can take up alone, each with where to start, what to return and when it is done.
