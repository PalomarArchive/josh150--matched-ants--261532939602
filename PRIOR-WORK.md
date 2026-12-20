# Prior work

The two halves of the comparison rest on known results. The search for the combination was limited, so priority is unknown.

## Returns

D. Gale, J. Propp, S. Sutherland and S. Troubetzkoy, [Further Travels with My Ant](https://arxiv.org/abs/math/9501233), §4, prove that an ant whose word has the even run-length property returns home infinitely often. They say the property was first proved by Bernd Rümmler for one ant and generalized by Troubetzkoy, and that their argument is Propp's reworking of those proofs.

- Their condition is on cyclic runs, so it covers words such as LRRL. `paired_return` needs the pairs aligned from the first letter. It is a special case of their result.
- Their Lemma 1 uses the Jordan curve theorem. They remark that the step can be made rigorous without its full force, and that some plane topology is needed because the claim fails on a torus. The parity count here is one way to do that. We do not claim it as a new idea.

L. A. Bunimovich and S. Troubetzkoy, [Recurrence properties of Lorentz lattice gas cellular automata](https://doi.org/10.1007/BF01049035), J. Stat. Phys. 67 (1992), 289–302. Gale and coauthors cite it for the theorem that an ant's track is always unbounded. We have not been able to read it. On 19 December 2026 we found only the publisher's paid copy. Its title suggests it may also bear on returns, so it should be checked before any claim about the method of proof.

## Highways

A. Gajardo, V. H. Lutfalla and M. Rao, [Ants on the highway](https://arxiv.org/abs/2409.10124), §4, construct highways for the words L^(2k)R. Theorem 1 gives period 16k+2 for k > 1, and Remark 2 notes the period-18 highway of LLR. LLR and LLRLLR define the same ant, so this is the same period and drift as in `prefix_highway`. They start from a chosen pattern. Here the ant starts from a blank grid and the rest of the word is free.

Tim McNamara's [ant experiments](https://github.com/timclicks/turmite-autoresearch/blob/e380b1ee9190a018428fb4fe224582035bc06da7/notes/frontier-results.md) report words that share the path of RRL. His [rule census](https://github.com/timclicks/turmite-autoresearch/blob/e380b1ee9190a018428fb4fe224582035bc06da7/research-outputs/data-papers/rule-census/rule_census.csv) records period 18 and drift (1,1) for all 127 listed words starting RRLRRL, up to length 12. An unpublished Wander survey recorded the same travel up to length 13. These are observations from finite runs.

We found no earlier mention of the period-38 word, whose 15 letters are beyond that census. Our search was also limited.

## The parity conditions

Hao Ke, [Maximal Separated Phase Clocks and Spatial Charges for Cyclic Langton Ants](https://doi.org/10.5281/zenodo.23844710), §6, gives the face parities for left and right turns. The sector here fixes the left-turn one.

## Searches

On 19 December 2026 we searched for a machine-checked proof of even-run returns, for pairs of ants with matching statistics and opposite fates, and for the parity step. None was found. Three web searches cannot establish priority.
