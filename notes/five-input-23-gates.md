# Why 22 AND/OR gates are not enough: a proof outline for the five-input instance

*Covers L-meta-90267 (PR #92020, at most 21 gates) and L-meta-90272 (PR #92642, at most 22 gates). The Lean files in those PRs are the complete, kernel-checked proofs. This note only explains them.*

## Statement

There are 19 monotone Boolean functions of the inputs x0, ..., x4: 18 network functions, plus T(x) = "at least two of x0, x1, x2, x4 are true". The claim is that no list of at most 22 fan-in-two AND/OR gates has a wire equal to each of the 19. The desk reports a 23-gate list, so if that list is right, 23 is exact. We did not check the construction.

## Step 1: the network functions cost 18 gates (the desk's reduction)

The 18 network functions are pairwise distinct, and none of them is an input or a constant. So any list that computes them all spends 18 distinct gates on them. Remove those gates and keep their outputs as free wires. The remaining gates, at most 4, must then compute T from 23 free wires: the 5 inputs and the 18 network functions. This reduction is stated in the desk's context for the unit; the formal proof carries it out in `contradiction_of_freeIdx`. Gates with no inputs and gates that read later wires only give constants or copies, so they do not help.

What is left: **T cannot be built with 4 AND/OR gates over these 23 wires.** The 21-gate unit is the same claim with 3 gates. The 22-gate result implies the 21-gate one, but the two were proved independently and by different arguments (see the section on the 21-gate companion).

## Step 2: look at only 10 points and 24 pairs

T is monotone. It has 6 minimal true points: the pairs of {x0, x1, x2, x4}. It also has 4 maximal false points: one of x0, x1, x2, x4 together with x3. That makes 24 (true point, false point) pairs. A wire *separates* a pair if it is 1 on the true point and 0 on the false point. T separates all 24 pairs.

The key observation is that an AND or OR gate separates a pair only if one of its two inputs already separates it (`ops_differs`). For AND, the output is 1 on the true point only if both inputs are, and 0 on the false point only if one of them is. That input separates the pair. OR is the mirror case. So separation is never created, only inherited. Any set of wires that a short gate list reduces to T must already separate all 24 pairs between its wires (`cuts_full`).

Each wire is recorded only by its values on these 10 points, as a 48-bit vector: 24 bits for the true side of each pair and 24 for the false side.

## Step 3: shrink the starting wires

Restricted to the 10 points, some free wires are useless. A wire that is 0 on all 6 true points, or 1 on all 4 false points, is no better than a constant, and a constant cannot help reach T. The proof formalises "no better than" as a dominance order (`Dom`): higher on true points and lower on false points. AND and OR are monotone for this order, and T is maximal in it. After this step, every one of the 23 free wires is either useless in this sense (the input x3, for example, is 0 on all six true points) or equal to one of 10 vectors (`initU`). This is checked wire by wire in `enc48_inps` and `enc48_tables18`. The proof also shows that every later wire is either useless or dominated by a wire built from these 10 vectors with no more gates (`prefix_sim`).

## Step 4: a short build only uses a few wires

If T can be reached from a set of wires with k gates, it can be reached from a subset of at most k + 1 of them, where every wire in the subset is actually used (`compress`, `live_card`). So with 4 gates only subsets of at most 5 of the 10 vectors matter, and each subset must jointly separate all 24 pairs (Step 2).

## Step 5: finite search, checked by the kernel

The remaining space is small: subsets of at most 5 of the 10 vectors, then every choice of the next gate (which two live wires, AND or OR). After each gate the search keeps only wire sets that still separate all 24 pairs, and only as many wires as the remaining gates can still use. This search is a Lean function (`search`). It is proved complete (`search_complete`), so it finds a build whenever one exists, and it evaluates to `false` for 4 gates under `decide +kernel` (`search_false`). No `native_decide` and no extra axioms are used.

## The 21-gate companion (L-meta-90267)

The proof for at most 21 gates (3 gates left for T) uses the same reduction but a more direct search on full 32-point truth tables. It starts from the set U of constants, inputs and the 18 network tables. It lists every table that one gate can produce from U (`U1`). It then uses a simple fact: if T = a AND b, then both a and b lie above T (a ≥ T pointwise), and if T = a OR b, then both lie below T. So at each layer only the few tables above or below T can still lead to T. The kernel checks that T does not appear within 3 gates (`rch3_false`).

## What is checked and what is not

- Everything above is checked by the Lean kernel in the two PR files, including the reduction, the 10-point encoding, dominance, compression and the search.
- What we did not do: find the 23-gate construction (the desk holds it), or state any general method. We believe the pair-separation and dominance pruning are standard ideas for monotone circuits, though we did not check the literature. The contribution is making them small enough that the kernel can close the case.

*Written with AI coding agents (Claude Code) under the direction of @MiguelTorresPerez.*
