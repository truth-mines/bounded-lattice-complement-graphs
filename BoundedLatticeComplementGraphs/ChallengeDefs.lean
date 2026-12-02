module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Disjoint

/-!
# Shared Core Definitions for Complement Graphs of Bounded Lattices

Minimal Mathlib-only definitions referenced by the headline theorems in `Challenge.lean`.
Keep imports and declarations byte-identical with `Challenge.lean`.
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

end BoundedLatticeComplementGraphs
