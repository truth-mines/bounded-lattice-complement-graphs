module

public import BoundedLatticeComplementGraphs.ComplementGraph
public import BoundedLatticeComplementGraphs.UniversalRealization
public import BoundedLatticeComplementGraphs.TriangleFreeObstruction

/-!
# Complement Graphs of Bounded Lattices: Main Theorems

This module exports the bundled connected-component classification, explicit finite pentagon
component realization, and sharp triangle-free whole-graph obstruction for complement graphs of
bounded lattices, resolving the `C_5`-component open question from the Conclusion of
Joel Kuperman and Pedro Sánchez Terraf, *The associative-poset point of view on right regular
bands* (`arXiv:2511.05721`).
-/

set_option autoImplicit false

@[expose] public section

namespace BoundedLatticeComplementGraphs

universe u

/-- **Universal Connected-Component Classification**: every nonempty connected simple graph
`graph : SimpleGraph V` occurs as a non-extremal connected component of `complementGraph L` for a
complete bounded lattice `L`, finite whenever `Finite V`. -/
theorem boundedLattice_complementComponent_classification {V : Type u}
    (graph : SimpleGraph V) [Nonempty V] (hConn : graph.Connected) :
    ∃ (L : Type u) (_ : CompleteLattice L),
      (Finite V → Finite L) ∧
      ∃ root : L, root ≠ ⊥ ∧ root ≠ ⊤ ∧
        IsConnectedComponentIso graph ((complementGraph L).connectedComponentMk root) :=
  exists_completeLattice_component_iso graph hConn

/-- **Explicit Pentagon Component Realization**: there exists a finite complete bounded lattice `L`
having `pentagonGraph` (`C_5`) as a non-extremal connected component of `complementGraph L`. -/
theorem pentagonGraph_component_realization :
    ∃ (L : Type) (_ : CompleteLattice L) (_ : Finite L) (root : L),
      root ≠ ⊥ ∧ root ≠ ⊤ ∧
        IsConnectedComponentIso pentagonGraph ((complementGraph L).connectedComponentMk root) :=
  exists_finite_boundedLattice_pentagon_component

/-- **Triangle-Free Complement Obstruction**: for every bounded lattice `L`,
1. if `(nonExtremalComplementGraph L)ᶜ` is triangle-free, then it equals the comparability graph of
   strict order on `L \ {⊥, ⊤}`;
2. for every `halfLen ≥ 2`, `nonExtremalComplementGraph L` is not isomorphic to
   `(oddCycleGraph halfLen)ᶜ`;
3. in particular, `nonExtremalComplementGraph L` is not isomorphic to `pentagonGraph`. -/
theorem boundedLattice_triangleFree_complement_obstruction (L : Type u)
    [Lattice L] [BoundedOrder L] :
    (IsTriangleFree (nonExtremalComplementGraph L)ᶜ →
      ∀ left right : NonExtremal L,
        (nonExtremalComplementGraph L)ᶜ.Adj left right ↔
          left.val < right.val ∨ right.val < left.val) ∧
    (∀ halfLen : ℕ, 2 ≤ halfLen →
      ¬ Nonempty (nonExtremalComplementGraph L ≃g (oddCycleGraph halfLen)ᶜ)) ∧
    ¬ Nonempty (nonExtremalComplementGraph L ≃g pentagonGraph) :=
  ⟨fun hTriFree _ _ => nonExtremalComplementGraph_compl_adj_iff_comparable hTriFree,
   fun _ hLen => not_nonExtremalComplementGraph_iso_oddCycle_compl hLen,
   not_nonExtremalComplementGraph_iso_pentagon⟩

end BoundedLatticeComplementGraphs
