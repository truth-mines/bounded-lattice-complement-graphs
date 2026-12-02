# Complement graphs of bounded lattices (Lean 4)

This repository contains a standalone Lean 4.35.0 formalization resolving the pentagon-component open question from the Conclusion of Joel Kuperman and Pedro Sánchez Terraf, *The associative-poset point of view on right regular bands* ([`arXiv:2511.05721`](https://arxiv.org/abs/2511.05721)). It proves the complete classification of connected components of complement graphs of bounded lattices, together with a sharp triangle-free complement obstruction distinguishing whole non-extremal complement graphs from connected components.

Lean 4 verifies all ten compared theorems without `sorry`, without `native_decide`, and using only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical summary

For a bounded lattice $L$, the complement graph `complementGraph L` has vertex set $L$, with distinct vertices $x$ and $y$ adjacent when `IsCompl x y` holds ($x \wedge y = \bot$ and $x \vee y = \top$). The non-extremal complement graph `nonExtremalComplementGraph L` is the induced subgraph on `NonExtremal L` ($L \setminus \{\bot, \top\}$). In every nontrivial bounded lattice, complementary elements are automatically distinct, and $\{\bot, \top\}$ forms an isolated $K_2$ component disjoint from every non-extremal component (`extremal_notMem_component_of_ne_extremal`).

In the Conclusion of [`arXiv:2511.05721`](https://arxiv.org/abs/2511.05721), Kuperman and Sánchez Terraf asked which graphs belong to the class $K_R$ of complement graphs $(L, C)$ of bounded lattices, noted that the pentagon $C_5$ cannot be obtained as the whole non-extremal complement graph, and left open whether $C_5$ can occur as one of the connected components of a graph in $K_R$. While characterizing all whole graphs in $K_R$ without isolated vertices remains open in general, this formalization proves two complementary universe-polymorphic results.

1. **Universal connected-component classification (`boundedLattice_complementComponent_classification`, `pentagonGraph_component_realization`).** Every nonempty connected simple graph `graph : SimpleGraph V` (finite or infinite, across all universe levels `V : Type u`) occurs as a non-extremal connected component of `complementGraph L` for a complete bounded lattice `L`, which is finite whenever `Finite V`. The proof builds a five-layer poset `LayeredVertex graph` and takes its Dedekind-MacNeille completion `MacNeilleLattice graph` (following H. M. MacNeille, [*Partially ordered sets*, Trans. Amer. Math. Soc. 42, 416-460, 1937](https://doi.org/10.1090/S0002-9947-1937-1501929-X)). In particular, `pentagonGraph` ($C_5$) occurs as a non-extremal connected component of `complementGraph L` for a finite complete bounded lattice `L` (the formalized construction yields a 58-element complete bounded lattice for $C_5$).
2. **Triangle-free complement obstruction (`nonExtremalComplementGraph_compl_adj_iff_comparable`, `not_nonExtremalComplementGraph_iso_oddCycle_compl`, `not_nonExtremalComplementGraph_iso_pentagon`, `boundedLattice_triangleFree_complement_obstruction`).** For every bounded lattice `L`, if `(nonExtremalComplementGraph L)ᶜ` is triangle-free, then `(nonExtremalComplementGraph L)ᶜ` equals the comparability graph of the strict lattice order `<` on `NonExtremal L`. Because every odd cycle `oddCycleGraph halfLen` of length $2 \cdot \mathrm{halfLen} + 1 \ge 5$ (`2 ≤ halfLen`) is triangle-free (`oddCycleGraph_isTriangleFree`) yet admits no transitive orientation (`oddCycleGraph_not_comparability`), no bounded lattice `L` satisfies `nonExtremalComplementGraph L ≃g (oddCycleGraph halfLen)ᶜ`. Since `pentagonGraph` (`oddCycleGraph 2`) is self-complementary, no bounded lattice `L` satisfies `nonExtremalComplementGraph L ≃g pentagonGraph`. This cleanly separates whole non-extremal complement graphs from connected components.

## Compared theorems

`comparator.json` verifies ten public theorems in `Challenge.lean` against `Solution.lean`.

1. `BoundedLatticeComplementGraphs.extremal_notMem_component_of_ne_extremal`. Every connected component of `complementGraph L` containing a non-extremal vertex contains neither `⊥` nor `⊤`.
2. `BoundedLatticeComplementGraphs.boundedLattice_complementComponent_classification`. Every nonempty connected simple graph `graph : SimpleGraph V` occurs as a non-extremal connected component of `complementGraph L` for a complete bounded lattice `L`, finite whenever `Finite V`.
3. `BoundedLatticeComplementGraphs.pentagonGraph_component_realization`. There exists a finite complete bounded lattice `L` having `pentagonGraph` ($C_5$) as a non-extremal connected component of `complementGraph L`.
4. `BoundedLatticeComplementGraphs.nonExtremalComplementGraph_compl_adj_iff_comparable`. If `(nonExtremalComplementGraph L)ᶜ` is triangle-free, then two non-extremal elements are adjacent in `(nonExtremalComplementGraph L)ᶜ` if and only if they are strictly comparable in `L`.
5. `BoundedLatticeComplementGraphs.oddCycleGraph_connected`. Every odd cycle `oddCycleGraph halfLen` with `1 ≤ halfLen` is connected.
6. `BoundedLatticeComplementGraphs.oddCycleGraph_isTriangleFree`. Every odd cycle `oddCycleGraph halfLen` with `2 ≤ halfLen` is triangle-free.
7. `BoundedLatticeComplementGraphs.oddCycleGraph_not_comparability`. No odd cycle `oddCycleGraph halfLen` with `2 ≤ halfLen` is the comparability graph of a transitive relation.
8. `BoundedLatticeComplementGraphs.not_nonExtremalComplementGraph_iso_oddCycle_compl`. For every `2 ≤ halfLen`, no bounded lattice `L` has `nonExtremalComplementGraph L ≃g (oddCycleGraph halfLen)ᶜ`.
9. `BoundedLatticeComplementGraphs.not_nonExtremalComplementGraph_iso_pentagon`. No bounded lattice `L` has `nonExtremalComplementGraph L ≃g pentagonGraph`.
10. `BoundedLatticeComplementGraphs.boundedLattice_triangleFree_complement_obstruction`. Bundled obstruction combining items 4, 8, and 9 for every bounded lattice `L : Type u`.

## Repository layout

| File | Role |
|---|---|
| `Challenge.lean` | Minimal Mathlib-only definitions and `sorry`-stubbed statements of the 10 compared theorems |
| `BoundedLatticeComplementGraphs/ChallengeDefs.lean` | Byte-identical core definitions shared with `Solution` (zero `sorry`) |
| `BoundedLatticeComplementGraphs/ComplementGraph.lean` | Basic complement-graph lemmas and extremal isolation (`extremal_notMem_component_of_ne_extremal`) |
| `BoundedLatticeComplementGraphs/UniversalRealization.lean` | Five-layer poset `LayeredVertex`, Dedekind-MacNeille completion `MacNeilleLattice`, `masterClosureDichotomy`, `isCompl_embedVertex_iff`, `not_isCompl_of_notMem_range_embedVertex`, and `exists_completeLattice_component_iso` |
| `BoundedLatticeComplementGraphs/TriangleFreeObstruction.lean` | Triangle-free comparability theorem, odd-cycle connectivity, triangle-freeness, non-comparability, pentagon self-complementarity, and odd-cycle/pentagon obstructions |
| `BoundedLatticeComplementGraphs/Main.lean` | Exports `boundedLattice_complementComponent_classification`, `pentagonGraph_component_realization`, and `boundedLattice_triangleFree_complement_obstruction` |
| `BoundedLatticeComplementGraphs.lean` | Library root re-exporting all package modules |
| `Solution.lean` | Entry module re-exporting `BoundedLatticeComplementGraphs` |
| `PROOF.md` | Mathematical proof overview linked to Lean declarations |

## Verification

Build the challenge and solution targets and run Palomar Comparator (Lean `v4.35.0`):

```bash
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

For multi-kernel verification (Lean's kernel plus `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, and `con-ron`), run:

```bash
lake comparator --paranoid --config comparator.json
```

If `bubblewrap` user namespaces are unavailable in your environment, pass `--inadvisably-no-sandbox`.

## License

MIT. See [`LICENSE`](LICENSE).
