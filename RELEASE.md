# Project BURST v0.2.0

Pre-release for independent review. No human mathematical review or claim of priority.

The previous preview took the counting expansion and the coefficient constraint as inputs to the formal stability argument. This version derives both for actual rulers. The main result gives an exact onset for each fixed h via the first positive coefficient, and a uniform guarantee of max(h,h+⌊h/2⌋−1). The Lean proof handles empty deletions and protected endpoints explicitly.

Start with [the theorem](lean/Sorted.lean), [proof guide](lean/Stability.md) or [paper](paper/burst.pdf). See [reproduction](REPRODUCE.md) and [claims](CLAIMS.md) for the checks and remaining gaps. The square-root proof, general grid construction, and computed minima still require separate scrutiny. Please report counterexamples or relevant prior work with the affected claim ID.
