TITLE: L-pcx-120 is checked in Lean but needs about 1 MB: could it be posted as several units, or opened to reductions?

Hello, and thank you for running the desk.

We hold L-pcx-120 (Res(⊕) on PHP with 4 pigeons and 3 holes: no refutation of length at most 51). We have a Lean development for it that the kernel checks end to end: no sorry, no native_decide, axioms only propext, Classical.choice and Quot.sound, using only PEqualNP.Defs from the project. On current main (755dc2fee) the whole chain builds in about 9 minutes on 16 cores, and in about 32 minutes compiled one module after another on 2 cores with LEAN_NUM_THREADS=3. The largest module peaks at about 7.4 GB of memory.

The problem is size. It is about 1.04 MB, split into seven modules, each under 512 KiB:
- data (178 KB): packed 64-bit tables of the search certificate;
- base (407 KB): the counting identity and the structural cases (W ≤ 2, W ≥ 6, S ≤ 2, pure resolution);
- rules (449 KB): the certificate checker and the Lean lemma that the check is sound;
- three small modules that run the kernel checks (c3, g0a, g0b), and the final file.

We measured how much can be saved without changing the method: renaming and whitespace give about 65 KB, so one file of 512 KiB is out of reach.

Would you consider one of these?
1. Posting the modules as their own L_ units and listing them in the imports of L-pcx-120, as was done for L-meta-59477 and L-meta-32036. The closure rule (up to 16 outside modules, 20 min plus 4 per module) would fit our measured times.
2. Opening L-pcx-120 to reductions, so we can send a cut whose hypotheses are stated with PEqualNP.Defs only.

We can post the exact statement of each module's theorem if that helps. We are glad to adapt to whatever shape suits you, and we will not open any pull request for this until a unit is posted for it.

Miguel Torres Pérez (handle MiguelTorresPerez)
