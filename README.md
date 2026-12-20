# Same statistics, opposite fates

**Two Langton ants look identical for four moves. One leaves forever and the other always comes back.**

Project direction and maintenance: Josh Miller · Wander research · Lean 4.37.0

A generalized Langton ant walks on a square grid. Each cell counts the visits it has had, and a cyclic word of Ls and Rs says which way the ant turns on each visit. Take two words of length 20:

| Word | From a blank grid |
|---|---|
| F = LL R LL R LLLL R¹⁰ | From move 93 on, it travels one cell west and one south every 18 moves, forever |
| G = L⁸ R¹² | It returns to its starting position and heading infinitely often |

Put both ants on a finite grid with wraparound and choose the starting state at random from a natural class of states. Suppose you can see the ant, and one bit in each cell: whether the cell has made an odd number of left turns in its current cycle. Then no test on the first four moves can tell F from G. A history of five moves can. A single snapshot never can, at any time.

Lean proves this for an infinite family, with no unproved assumption. The statements are in [Challenge.lean](Challenge.lean) and the proofs start at [Solution.lean](Solution.lean).

## The five theorems

For integers m ≥ 3 and even n ≥ 2m+4, let

    F = LL R LL R L^(2m−4) R^(n−2m−2)
    G = L^(2m) R^(n−2m).

1. **matched_pair** is the main result.
   - Both words have length n, neither is a power of a shorter word, and each has m marked phases.
   - On every torus with even sides at least 4, each ant permutes a finite, nonempty set of states. With each state in an ant's own set equally likely, the visible histories of F and G have the same law through four moves and different laws at five.
   - From a blank plane, F travels forever with period 18 and G returns home infinitely often.
2. **every_weight** says each rational number strictly between 0 and 1 equals m/(n−m) for some allowed pair. In the finite model this ratio is the weight of a marked cell, by a short count that is not part of the theorem.
3. **paired_return** says every word of even length made of aligned equal pairs, such as LL RR RR LL, returns home infinitely often.
4. **prefix_highway** says every word starting LLRLLR, or its mirror RRLRRL, travels with period 18 from move 93. The rest of the word is never read, a fact proved in [Escape.lean](MatchedAnts/Escape.lean) and not part of the statement.
5. **slow_highway** says LLRRRLRLRRRRRRR travels with period 38 from move 506. It has length 15 and three marked phases, like RRLRRL R⁹, so matching those numbers does not fix the speed either.

## What “look identical” means

A phase is **marked** when an odd number of Ls come before it in the word. The visible state is the set of marked cells together with the ant's position and heading.

The random start is uniform over a set called the **sector**. It fixes two things that the motion preserves: which cells the ant can enter vertically, and one parity condition linking the marks to the ant's position. A blank grid satisfies both. The marks depend on the word, so F and G have different sectors of the same size.

A second parity condition of the same kind exists for right turns, and the sector does not fix it. This matters. On a 4 × 4 torus, also fixing the second condition to its blank value separates this F and G before they move. That last fact is an exact count from earlier unpublished Wander work, not one of the Lean theorems.

## Why F leaves

The ant's first 111 moves are a finite calculation. Compare moves 93 and 111. Ahead of the ant, the visit counts are the same after a shift of one cell diagonally. The 18 moves between stay in that region, so they repeat, and the same comparison holds again after each repeat. No cell is ever read at a count above five, so letters after the sixth never matter. See [Escape.lean](MatchedAnts/Escape.lean).

The 15-letter word uses the same argument with its own certificate.

## Why G returns

Freeze the grid when the ant is home and follow the path its current turns would give. Almost all cells are untouched, so the path closes up. The ant follows the same path as long as no cell it enters twice changes its turn in between.

In a word made of equal pairs, only a cell on the second letter of a pair could cause trouble. A parity count rules it out. For each unit square, count the earlier turns of one kind made along a diagonal ray leaving it. At home, this parity differs on the two sides of a cell exactly when the cell is on the second letter of a pair. Along the path the parity stays the same, so the path cannot pass such a cell twice. The ant comes home, and the argument starts again. See [Return.lean](MatchedAnts/Return.lean).

This follows the proof of Gale, Propp, Sutherland and Troubetzkoy, with the parity count in place of the Jordan curve theorem.

## Why four moves agree

An ant cannot revisit a cell within its first four reads. At four different cells, relabelling the phases one cell at a time turns F's letters into G's and keeps every mark. At the fifth read the ant can be back where it started, and the order of the letters shows. See [Torus.lean](MatchedAnts/Torus.lean) and [Words.lean](MatchedAnts/Words.lean).

## What this does not show

- Any link between the two settings. The matching statistics concern a random start on a torus, and the two fates concern a blank plane. Nothing is proved about long runs on the torus or about statistics on the plane.
- How often G returns, or how far it goes between returns.
- That 93, 506, 18 or 38 is the smallest possible value.
- Anything about the ant RRRLL, whose spread on a blank grid first motivated this work.
- The return theorem for pairs that start at an odd phase, such as LRRL. Gale and coauthors cover those too.
- Priority. Infinite returns and the period-18 highway were known. We found no earlier statement of the matched comparison, but the search was limited. See [PRIOR-WORK.md](PRIOR-WORK.md).

## Check it

You need Elan, Bash and Python 3.9 or later.

```bash
shasum -a 256 -c SHA256SUMS
lake exe cache get
bash scripts/check.sh
bash scripts/independent.sh
```

`check.sh` builds the project and confirms five things: the Challenge has the same text for its definitions and statements as the proofs, the axioms are only `propext`, `Classical.choice` and `Quot.sound`, every file uses Lean's module system, `leanchecker` accepts every proof module, and sample runs match a [separate Python model](scripts/model.py). `independent.sh` checks the five theorems again with Lean4Lean. Saved output: [local checks](verification/local.log) and [Lean4Lean](verification/independent.log).

Lean's Comparator checks that the statements also have the same meaning. Use a fresh checkout on Linux with bubblewrap and run `bash scripts/compare.sh`. The [saved comparison](verification/comparator.log) is from a Debian 13 virtual machine with the sandbox on, starting with no compiled project files. All six kernel passes accepted the five theorems. It begins with the hashes of the files it checked. This was a local run, not Palomar's hosted check.

`bash scripts/metadata.sh` checks [formalization.yaml](formalization.yaml) against Palomar's pinned rules. It needs PyYAML and a network connection. The [preflight workflow](.github/workflows/palomar-preflight.yml) runs only when started by hand.

## Credits and rights

Josh Miller directed the project and maintains it. The mathematics, code and text were generated by AI. A Wander agent recorded the RRLRRL prefix behavior. OpenAI GPT-6.3 Astra in Codex wrote the original family argument and the first Lean highway proofs on 17 December 2026. Both are unpublished internal drafts of this project, identified by SHA-256 in [formalization.yaml](formalization.yaml), which also says which results are first presented here. Anthropic Claude Opus 5.5 wrote the Lean proof of the family, including the parity step, and prepared this package. A separate Claude session reviewed the statements. No human has independently reviewed the work.

To the extent Josh Miller holds copyright in the project's own materials, he licenses it under the [MIT License](LICENSE). See [NOTICE](NOTICE).
