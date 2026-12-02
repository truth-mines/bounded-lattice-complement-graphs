module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Disjoint

/-!
# Complement Graphs of Bounded Lattices

In the Conclusion of *The associative-poset point of view on right regular bands*
(`arXiv:2511.05721`), Joel Kuperman and Pedro Sánchez Terraf asked which graphs arise as complement
graphs of bounded lattices, noted that the pentagon `C_5` cannot be obtained as the whole
non-extremal complement graph, and left open whether `C_5` occurs as a connected component of the
complement graph of a bounded lattice.

This challenge states ten theorems settling the connected-component problem completely for all
nonempty connected simple graphs and proving a sharp triangle-free complement obstruction for whole
non-extremal complement graphs:

1. `BoundedLatticeComplementGraphs.extremal_notMem_component_of_ne_extremal`
2. `BoundedLatticeComplementGraphs.boundedLattice_complementComponent_classification`
3. `BoundedLatticeComplementGraphs.pentagonGraph_component_realization`
4. `BoundedLatticeComplementGraphs.nonExtremalComplementGraph_compl_adj_iff_comparable`
5. `BoundedLatticeComplementGraphs.oddCycleGraph_connected`
6. `BoundedLatticeComplementGraphs.oddCycleGraph_isTriangleFree`
7. `BoundedLatticeComplementGraphs.oddCycleGraph_not_comparability`
8. `BoundedLatticeComplementGraphs.not_nonExtremalComplementGraph_iso_oddCycle_compl`
9. `BoundedLatticeComplementGraphs.not_nonExtremalComplementGraph_iso_pentagon`
10. `BoundedLatticeComplementGraphs.boundedLattice_triangleFree_complement_obstruction`
-/

set_option autoImplicit false

@[expose] public section

namespace BoundedLatticeComplementGraphs

section ComplementGraphDefs

universe u v

/-- The subtype of non-extremal elements `L \ {⊥, ⊤}` of a bounded order. -/
abbrev NonExtremal (L : Type u) [Bot L] [Top L] : Type u :=
  { elem : L // elem ≠ ⊥ ∧ elem ≠ ⊤ }

/-- The complement graph of a bounded lattice `L`: vertices `left` and `right` are adjacent iff
they are distinct complements in `L`. -/
def complementGraph (L : Type u) [Lattice L] [BoundedOrder L] : SimpleGraph L where
  Adj left right := left ≠ right ∧ IsCompl left right
  symm := ⟨fun _ _ hAdj => ⟨hAdj.1.symm, hAdj.2.symm⟩⟩
  loopless := ⟨fun _ hAdj => hAdj.1 rfl⟩

/-- The non-extremal complement graph of a bounded lattice `L`, induced on `L \ {⊥, ⊤}`. -/
def nonExtremalComplementGraph (L : Type u) [Lattice L] [BoundedOrder L] :
    SimpleGraph (NonExtremal L) :=
  (complementGraph L).comap Subtype.val

/-- `graph` is isomorphic to a non-extremal connected component `comp` of `complementGraph L`,
meaning `comp` contains neither `⊥` nor `⊤` and its induced subgraph is isomorphic to `graph`. -/
def IsConnectedComponentIso {V : Type u} {L : Type v} [Lattice L] [BoundedOrder L]
    (graph : SimpleGraph V) (comp : (complementGraph L).ConnectedComponent) : Prop :=
  (⊥ : L) ∉ comp.supp ∧ (⊤ : L) ∉ comp.supp ∧
    Nonempty (graph ≃g (complementGraph L).induce comp.supp)

end ComplementGraphDefs

section ObstructionDefs

universe u

/-- A simple graph is triangle-free if no three vertices are pairwise adjacent. -/
def IsTriangleFree {W : Type u} (graph : SimpleGraph W) : Prop :=
  ∀ left mid right : W, graph.Adj left mid → graph.Adj mid right → graph.Adj left right → False

/-- Vertex set `ZMod (2 * halfLen + 1)` of the odd cycle of length `2 * halfLen + 1`. -/
abbrev OddCycleVertex (halfLen : ℕ) : Type :=
  ZMod (2 * halfLen + 1)

/-- The odd cycle graph `C_{2 * halfLen + 1}` on `ZMod (2 * halfLen + 1)`. -/
def oddCycleGraph (halfLen : ℕ) : SimpleGraph (OddCycleVertex halfLen) where
  Adj left right := left ≠ right ∧ (right - left = 1 ∨ left - right = 1)
  symm := ⟨fun _ _ hAdj => ⟨hAdj.1.symm, hAdj.2.symm⟩⟩
  loopless := ⟨fun _ hAdj => hAdj.1 rfl⟩

/-- The pentagon cycle graph `C_5` on `ZMod 5`. -/
abbrev pentagonGraph : SimpleGraph (OddCycleVertex 2) :=
  oddCycleGraph 2

end ObstructionDefs

section HeadlineTheorems

universe u

/-- The connected component of a non-extremal vertex in `complementGraph L` contains neither `⊥`
nor `⊤`. -/
theorem extremal_notMem_component_of_ne_extremal {L : Type u} [Lattice L] [BoundedOrder L]
    {root : L} (hBot : root ≠ ⊥) (hTop : root ≠ ⊤) :
    (⊥ : L) ∉ ((complementGraph L).connectedComponentMk root).supp ∧
    (⊤ : L) ∉ ((complementGraph L).connectedComponentMk root).supp := by
  sorry

/-- **Universal Connected-Component Classification**: every nonempty connected simple graph
`graph : SimpleGraph V` occurs as a non-extremal connected component of `complementGraph L` for a
complete bounded lattice `L`, finite whenever `Finite V`. -/
theorem boundedLattice_complementComponent_classification {V : Type u}
    (graph : SimpleGraph V) [Nonempty V] (hConn : graph.Connected) :
    ∃ (L : Type u) (_ : CompleteLattice L),
      (Finite V → Finite L) ∧
      ∃ root : L, root ≠ ⊥ ∧ root ≠ ⊤ ∧
        IsConnectedComponentIso graph ((complementGraph L).connectedComponentMk root) := by
  sorry

/-- **Explicit Pentagon Component Realization**: there exists a finite complete bounded lattice `L`
having `pentagonGraph` (`C_5`) as a non-extremal connected component of `complementGraph L`. -/
theorem pentagonGraph_component_realization :
    ∃ (L : Type) (_ : CompleteLattice L) (_ : Finite L) (root : L),
      root ≠ ⊥ ∧ root ≠ ⊤ ∧
        IsConnectedComponentIso pentagonGraph ((complementGraph L).connectedComponentMk root) := by
  sorry

/-- **Triangle-Free Comparability Theorem**: for any bounded lattice `L`, if
`(nonExtremalComplementGraph L)ᶜ` is triangle-free, then two non-extremal elements are adjacent in
`(nonExtremalComplementGraph L)ᶜ` iff they are strictly comparable in `L`. -/
theorem nonExtremalComplementGraph_compl_adj_iff_comparable {L : Type u}
    [Lattice L] [BoundedOrder L]
    (hTriFree : IsTriangleFree (nonExtremalComplementGraph L)ᶜ)
    {left right : NonExtremal L} :
    (nonExtremalComplementGraph L)ᶜ.Adj left right ↔
      left.val < right.val ∨ right.val < left.val := by
  sorry

/-- Every odd cycle `oddCycleGraph halfLen` with `halfLen ≥ 1` is connected. -/
theorem oddCycleGraph_connected {halfLen : ℕ} (hLen : 1 ≤ halfLen) :
    (oddCycleGraph halfLen).Connected := by
  sorry

/-- Every odd cycle of length `2 * halfLen + 1 ≥ 5` (`halfLen ≥ 2`) is triangle-free. -/
theorem oddCycleGraph_isTriangleFree {halfLen : ℕ} (hLen : 2 ≤ halfLen) :
    IsTriangleFree (oddCycleGraph halfLen) := by
  sorry

/-- No odd cycle of length `2 * halfLen + 1 ≥ 5` (`halfLen ≥ 2`) is the comparability graph of a
transitive relation: edge orientations must alternate around the cycle, contradicting odd length. -/
theorem oddCycleGraph_not_comparability {halfLen : ℕ} (hLen : 2 ≤ halfLen)
    (strictLt : OddCycleVertex halfLen → OddCycleVertex halfLen → Prop)
    (hTrans : ∀ src mid dst, strictLt src mid → strictLt mid dst → strictLt src dst)
    (hComp : ∀ left right,
      (oddCycleGraph halfLen).Adj left right ↔ strictLt left right ∨ strictLt right left) :
    False := by
  sorry

/-- **Sharp Odd-Cycle Complement Obstruction**: for every `halfLen ≥ 2`, no bounded lattice `L`
has `nonExtremalComplementGraph L` isomorphic to `(oddCycleGraph halfLen)ᶜ`. -/
theorem not_nonExtremalComplementGraph_iso_oddCycle_compl {L : Type u}
    [Lattice L] [BoundedOrder L] {halfLen : ℕ} (hLen : 2 ≤ halfLen) :
    ¬ Nonempty (nonExtremalComplementGraph L ≃g (oddCycleGraph halfLen)ᶜ) := by
  sorry

/-- No bounded lattice `L` has `nonExtremalComplementGraph L` isomorphic to the pentagon `C_5`. -/
theorem not_nonExtremalComplementGraph_iso_pentagon {L : Type u}
    [Lattice L] [BoundedOrder L] :
    ¬ Nonempty (nonExtremalComplementGraph L ≃g pentagonGraph) := by
  sorry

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
    ¬ Nonempty (nonExtremalComplementGraph L ≃g pentagonGraph) := by
  sorry

end HeadlineTheorems

end BoundedLatticeComplementGraphs
