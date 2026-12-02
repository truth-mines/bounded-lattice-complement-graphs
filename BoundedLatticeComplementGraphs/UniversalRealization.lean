module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Set
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Order.Bounds.Basic
public import BoundedLatticeComplementGraphs.ComplementGraph

/-!
# Universal Layered-Poset Dedekind–MacNeille Realization

For any simple graph `graph : SimpleGraph V` (finite or infinite, universe-polymorphic `V : Type u`),
this module constructs a layered poset `LayeredVertex graph` and its Dedekind–MacNeille completion
`MacNeilleLattice graph` (a complete bounded lattice, finite whenever `Finite V`) such that:

1. `embedVertex graph : V → MacNeilleLattice graph` injects `V` into the non-extremal elements
   with `IsCompl (embedVertex graph u) (embedVertex graph v) ↔ graph.Adj u v`.
2. Every non-extremal element outside `Set.range (embedVertex graph)` has no complement in
   `MacNeilleLattice graph` (it is an isolated vertex of `complementGraph (MacNeilleLattice graph)`).
3. Consequently, for every nonempty connected simple graph `graph`, `graph` is isomorphic to a
   non-extremal connected component of `complementGraph (MacNeilleLattice graph)`.

This completely resolves the connected-component realization question raised in the Conclusion of
Joel Kuperman and Pedro Sánchez Terraf, *The associative-poset point of view on right regular
bands* (`arXiv:2511.05721`).
-/

set_option autoImplicit false

@[expose] public section

namespace BoundedLatticeComplementGraphs

universe u

section LayeredPoset

/-- The subtype of ordered non-adjacent pairs of vertices of `graph` (including every diagonal pair
`(vertex, vertex)` since `graph` is loopless). -/
abbrev NonAdjPair {V : Type u} (graph : SimpleGraph V) : Type u :=
  { pair : V × V // ¬ graph.Adj pair.1 pair.2 }

/-- The diagonal non-adjacent pair `(vertex, vertex)` associated with `vertex : V`. -/
def diagPair {V : Type u} (graph : SimpleGraph V) (vertex : V) : NonAdjPair graph :=
  ⟨(vertex, vertex), graph.loopless.irrefl vertex⟩

/-- The layered poset associated with a simple graph `graph`: a bottom element, a lower layer
indexed by non-adjacent pairs, a middle layer indexed by vertices, an upper layer indexed by
non-adjacent pairs, and a top element. -/
inductive LayeredVertex {V : Type u} (graph : SimpleGraph V) : Type u
  | bot
  | lower (pair : NonAdjPair graph)
  | mid (vertex : V)
  | upper (pair : NonAdjPair graph)
  | top

/-- The partial-order relation on `LayeredVertex graph`. -/
def layeredLe {V : Type u} {graph : SimpleGraph V} :
    LayeredVertex graph → LayeredVertex graph → Prop
  | .bot, _ => True
  | _, .top => True
  | .lower leftPair, .lower rightPair => leftPair = rightPair
  | .lower pair, .mid vertex => vertex = pair.val.1 ∨ vertex = pair.val.2
  | .lower _, .upper _ => True
  | .mid leftVertex, .mid rightVertex => leftVertex = rightVertex
  | .mid vertex, .upper pair => vertex = pair.val.1 ∨ vertex = pair.val.2
  | .upper leftPair, .upper rightPair => leftPair = rightPair
  | _, _ => False

theorem layeredLe_refl {V : Type u} {graph : SimpleGraph V} (node : LayeredVertex graph) :
    layeredLe node node := by
  cases node <;> trivial

theorem layeredLe_antisymm {V : Type u} {graph : SimpleGraph V}
    {left right : LayeredVertex graph}
    (hLeftRight : layeredLe left right) (hRightLeft : layeredLe right left) :
    left = right := by
  cases left <;> cases right <;> simp_all [layeredLe]

theorem layeredLe_trans {V : Type u} {graph : SimpleGraph V}
    {src midNode dst : LayeredVertex graph}
    (hSrcMid : layeredLe src midNode) (hMidDst : layeredLe midNode dst) :
    layeredLe src dst := by
  cases src <;> cases midNode <;> cases dst <;> simp_all [layeredLe]

instance instPartialOrderLayeredVertex {V : Type u} {graph : SimpleGraph V} :
    PartialOrder (LayeredVertex graph) where
  le := layeredLe
  le_refl := layeredLe_refl
  le_trans _ _ _ := layeredLe_trans
  le_antisymm _ _ := layeredLe_antisymm

@[simp]
theorem bot_le_layered {V : Type u} {graph : SimpleGraph V} (node : LayeredVertex graph) :
    (LayeredVertex.bot : LayeredVertex graph) ≤ node :=
  trivial

@[simp]
theorem layered_le_top {V : Type u} {graph : SimpleGraph V} (node : LayeredVertex graph) :
    node ≤ (LayeredVertex.top : LayeredVertex graph) := by
  cases node <;> trivial

@[simp]
theorem layered_le_bot_iff {V : Type u} {graph : SimpleGraph V} {node : LayeredVertex graph} :
    node ≤ LayeredVertex.bot ↔ node = LayeredVertex.bot := by
  cases node <;> simp [LE.le, layeredLe]

@[simp]
theorem top_le_layered_iff {V : Type u} {graph : SimpleGraph V} {node : LayeredVertex graph} :
    LayeredVertex.top ≤ node ↔ node = LayeredVertex.top := by
  cases node <;> simp [LE.le, layeredLe]

@[simp]
theorem lower_le_upper {V : Type u} {graph : SimpleGraph V}
    (leftPair rightPair : NonAdjPair graph) :
    (LayeredVertex.lower leftPair : LayeredVertex graph) ≤ LayeredVertex.upper rightPair :=
  trivial

@[simp]
theorem lower_le_mid_iff {V : Type u} {graph : SimpleGraph V}
    {pair : NonAdjPair graph} {vertex : V} :
    (LayeredVertex.lower pair : LayeredVertex graph) ≤ LayeredVertex.mid vertex ↔
      vertex = pair.val.1 ∨ vertex = pair.val.2 :=
  Iff.rfl

@[simp]
theorem mid_le_upper_iff {V : Type u} {graph : SimpleGraph V}
    {vertex : V} {pair : NonAdjPair graph} :
    (LayeredVertex.mid vertex : LayeredVertex graph) ≤ LayeredVertex.upper pair ↔
      vertex = pair.val.1 ∨ vertex = pair.val.2 :=
  Iff.rfl

@[simp]
theorem mid_le_mid_iff {V : Type u} {graph : SimpleGraph V} {left right : V} :
    (LayeredVertex.mid left : LayeredVertex graph) ≤ LayeredVertex.mid right ↔ left = right :=
  Iff.rfl

/-- If `V` is finite, then `LayeredVertex graph` is finite. -/
instance instFiniteLayeredVertex {V : Type u} [Finite V] (graph : SimpleGraph V) :
    Finite (LayeredVertex graph) := by
  let encode : LayeredVertex graph →
      Unit ⊕ Unit ⊕ V ⊕ NonAdjPair graph ⊕ NonAdjPair graph
    | .bot => Sum.inl ()
    | .top => Sum.inr (Sum.inl ())
    | .mid vertex => Sum.inr (Sum.inr (Sum.inl vertex))
    | .lower pair => Sum.inr (Sum.inr (Sum.inr (Sum.inl pair)))
    | .upper pair => Sum.inr (Sum.inr (Sum.inr (Sum.inr pair)))
  have hInj : Function.Injective encode := by
    intro left right hEq
    cases left <;> cases right <;> simp [encode] at hEq ⊢
    all_goals exact hEq
  exact Finite.of_injective encode hInj

end LayeredPoset

section MacNeilleCompletion

/-- The Dedekind–MacNeille closure operator `S ↦ lowerBounds (upperBounds S)` on sets of
`LayeredVertex graph`. -/
def upperLowerClosure {V : Type u} {graph : SimpleGraph V}
    (subset : Set (LayeredVertex graph)) : Set (LayeredVertex graph) :=
  lowerBounds (upperBounds subset)

theorem subset_upperLowerClosure {V : Type u} {graph : SimpleGraph V}
    (subset : Set (LayeredVertex graph)) :
    subset ⊆ upperLowerClosure subset :=
  fun _ hMem _ hUpper => hUpper hMem

theorem upperLowerClosure_mono {V : Type u} {graph : SimpleGraph V}
    {small large : Set (LayeredVertex graph)} (hSub : small ⊆ large) :
    upperLowerClosure small ⊆ upperLowerClosure large := by
  intro elem hElem bound hBound
  exact hElem (fun member hMember => hBound (hSub hMember))

theorem upperBounds_upperLowerClosure {V : Type u} {graph : SimpleGraph V}
    (subset : Set (LayeredVertex graph)) :
    upperBounds (upperLowerClosure subset) = upperBounds subset := by
  ext bound
  constructor
  · intro hBound elem hElem
    exact hBound (subset_upperLowerClosure subset hElem)
  · intro hBound elem hElem
    exact hElem hBound

theorem upperLowerClosure_idempotent {V : Type u} {graph : SimpleGraph V}
    (subset : Set (LayeredVertex graph)) :
    upperLowerClosure (upperLowerClosure subset) = upperLowerClosure subset :=
  congrArg lowerBounds (upperBounds_upperLowerClosure subset)

theorem upperLowerClosure_univ {V : Type u} {graph : SimpleGraph V} :
    upperLowerClosure (Set.univ : Set (LayeredVertex graph)) = Set.univ := by
  ext elem
  simp only [Set.mem_univ, iff_true]
  intro bound _
  exact subset_upperLowerClosure Set.univ (Set.mem_univ elem) ‹_›

theorem upperLowerClosure_singleton_bot {V : Type u} {graph : SimpleGraph V} :
    upperLowerClosure ({LayeredVertex.bot} : Set (LayeredVertex graph)) =
      {LayeredVertex.bot} := by
  ext elem
  constructor
  · intro hMem
    have hBotUpper : LayeredVertex.bot ∈ upperBounds ({LayeredVertex.bot} : Set (LayeredVertex graph)) := by
      intro member hMember
      rw [Set.mem_singleton_iff.mp hMember]
    exact Set.mem_singleton_iff.mpr (layered_le_bot_iff.mp (hMem hBotUpper))
  · exact fun hMem => subset_upperLowerClosure _ hMem

/-- The Dedekind–MacNeille completion of `LayeredVertex graph`: subsets fixed by
`upperLowerClosure`. -/
def MacNeilleLattice {V : Type u} (graph : SimpleGraph V) : Type u :=
  { subset : Set (LayeredVertex graph) // upperLowerClosure subset = subset }

@[ext]
theorem MacNeilleLattice.ext {V : Type u} {graph : SimpleGraph V}
    {left right : MacNeilleLattice graph} (hEq : left.val = right.val) :
    left = right :=
  Subtype.ext hEq

theorem upperLowerClosure_sInter {V : Type u} {graph : SimpleGraph V}
    (family : Set (MacNeilleLattice graph)) :
    upperLowerClosure (⋂ elem ∈ family, elem.val) = ⋂ elem ∈ family, elem.val := by
  apply Set.Subset.antisymm
  · intro node hNode
    simp only [Set.mem_iInter]
    intro elem hElem
    rw [← elem.property]
    exact upperLowerClosure_mono (fun _ hMem => (Set.mem_iInter₂.mp hMem) elem hElem) hNode
  · exact subset_upperLowerClosure _

theorem upperLowerClosure_inter {V : Type u} {graph : SimpleGraph V}
    (left right : MacNeilleLattice graph) :
    upperLowerClosure (left.val ∩ right.val) = left.val ∩ right.val := by
  apply Set.Subset.antisymm
  · intro node hNode
    refine ⟨?_, ?_⟩
    · rw [← left.property]
      exact upperLowerClosure_mono Set.inter_subset_left hNode
    · rw [← right.property]
      exact upperLowerClosure_mono Set.inter_subset_right hNode
  · exact subset_upperLowerClosure _

instance instCompleteLatticeMacNeille {V : Type u} (graph : SimpleGraph V) :
    CompleteLattice (MacNeilleLattice graph) where
  le left right := left.val ⊆ right.val
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ hLeftRight hRightLeft :=
    MacNeilleLattice.ext (Set.Subset.antisymm hLeftRight hRightLeft)
  top := ⟨Set.univ, upperLowerClosure_univ⟩
  le_top _ _ _ := Set.mem_univ _
  bot := ⟨{LayeredVertex.bot}, upperLowerClosure_singleton_bot⟩
  bot_le elem node hNode := by
    rw [Set.mem_singleton_iff.mp hNode, ← elem.property]
    intro bound _
    exact bot_le_layered bound
  inf left right := ⟨left.val ∩ right.val, upperLowerClosure_inter left right⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  sup left right := ⟨upperLowerClosure (left.val ∪ right.val), upperLowerClosure_idempotent _⟩
  le_sup_left _ _ := Set.Subset.trans Set.subset_union_left (subset_upperLowerClosure _)
  le_sup_right _ _ := Set.Subset.trans Set.subset_union_right (subset_upperLowerClosure _)
  sup_le left right bound hLeft hRight := by
    calc upperLowerClosure (left.val ∪ right.val)
        ⊆ upperLowerClosure bound.val := upperLowerClosure_mono (Set.union_subset hLeft hRight)
      _ = bound.val := bound.property
  sInf family := ⟨⋂ elem ∈ family, elem.val, upperLowerClosure_sInter family⟩
  isGLB_sInf family :=
    ⟨fun elem hElem node hNode => (Set.mem_iInter₂.mp hNode) elem hElem,
     fun bound hBound node hNode =>
       Set.mem_iInter₂.mpr (fun elem hElem => hBound hElem hNode)⟩
  sSup family := ⟨upperLowerClosure (⋃ elem ∈ family, elem.val), upperLowerClosure_idempotent _⟩
  isLUB_sSup family :=
    ⟨fun elem hElem node hNode =>
       subset_upperLowerClosure _ (Set.mem_biUnion hElem hNode),
     fun bound hBound => by
       calc upperLowerClosure (⋃ elem ∈ family, elem.val)
           ⊆ upperLowerClosure bound.val :=
             upperLowerClosure_mono (Set.iUnion₂_subset (fun elem hElem => hBound hElem))
         _ = bound.val := bound.property⟩

instance instFiniteMacNeilleLattice {V : Type u} [Finite V] (graph : SimpleGraph V) :
    Finite (MacNeilleLattice graph) :=
  Subtype.finite

instance instNontrivialMacNeilleLattice {V : Type u} (graph : SimpleGraph V) :
    Nontrivial (MacNeilleLattice graph) := by
  refine ⟨⟨⊥, ⊤, ?_⟩⟩
  intro hEq
  have hTopMem : (LayeredVertex.top : LayeredVertex graph) ∈ (⊥ : MacNeilleLattice graph).val := by
    rw [hEq]
    exact Set.mem_univ _
  have hTopEqBot : (LayeredVertex.top : LayeredVertex graph) = LayeredVertex.bot :=
    Set.mem_singleton_iff.mp hTopMem
  cases hTopEqBot

@[simp]
theorem bot_val_eq {V : Type u} {graph : SimpleGraph V} :
    (⊥ : MacNeilleLattice graph).val = {LayeredVertex.bot} :=
  rfl

@[simp]
theorem top_val_eq {V : Type u} {graph : SimpleGraph V} :
    (⊤ : MacNeilleLattice graph).val = Set.univ :=
  rfl

@[simp]
theorem inf_val_eq {V : Type u} {graph : SimpleGraph V}
    (left right : MacNeilleLattice graph) :
    (left ⊓ right).val = left.val ∩ right.val :=
  rfl

@[simp]
theorem sup_val_eq {V : Type u} {graph : SimpleGraph V}
    (left right : MacNeilleLattice graph) :
    (left ⊔ right).val = upperLowerClosure (left.val ∪ right.val) :=
  rfl

theorem bot_mem_val {V : Type u} {graph : SimpleGraph V} (elem : MacNeilleLattice graph) :
    LayeredVertex.bot ∈ elem.val := by
  rw [← elem.property]
  intro bound _
  exact bot_le_layered bound

theorem mem_val_of_le {V : Type u} {graph : SimpleGraph V} {elem : MacNeilleLattice graph}
    {small large : LayeredVertex graph} (hLe : small ≤ large) (hLarge : large ∈ elem.val) :
    small ∈ elem.val := by
  rw [← elem.property]
  intro bound hBound
  exact le_trans hLe (hBound hLarge)

theorem eq_bot_iff_subset_bot {V : Type u} {graph : SimpleGraph V}
    {elem : MacNeilleLattice graph} :
    elem = ⊥ ↔ elem.val ⊆ {LayeredVertex.bot} := by
  constructor
  · intro hEq
    rw [hEq]
    exact Set.Subset.rfl
  · intro hSub
    apply MacNeilleLattice.ext
    apply Set.Subset.antisymm hSub
    intro node hNode
    rw [Set.mem_singleton_iff.mp hNode]
    exact bot_mem_val elem

theorem eq_top_iff_top_mem {V : Type u} {graph : SimpleGraph V}
    {elem : MacNeilleLattice graph} :
    elem = ⊤ ↔ LayeredVertex.top ∈ elem.val := by
  constructor
  · intro hEq
    rw [hEq]
    exact Set.mem_univ _
  · intro hTopMem
    apply MacNeilleLattice.ext
    apply Set.eq_univ_of_forall
    intro node
    exact mem_val_of_le (layered_le_top node) hTopMem

theorem exists_ne_bot_of_ne_bot {V : Type u} {graph : SimpleGraph V}
    {elem : MacNeilleLattice graph} (hBot : elem ≠ ⊥) :
    ∃ node ∈ elem.val, node ≠ LayeredVertex.bot := by
  by_contra hAll
  push Not at hAll
  exact hBot (eq_bot_iff_subset_bot.mpr (fun node hNode => Set.mem_singleton_iff.mpr (hAll node hNode)))

theorem bot_notMem_upperBounds_of_ne_bot {V : Type u} {graph : SimpleGraph V}
    {elem : MacNeilleLattice graph} (hBot : elem ≠ ⊥) :
    LayeredVertex.bot ∉ upperBounds elem.val := by
  intro hUpper
  obtain ⟨node, hNodeMem, hNodeNe⟩ := exists_ne_bot_of_ne_bot hBot
  exact hNodeNe (layered_le_bot_iff.mp (hUpper hNodeMem))

theorem sup_ne_top_of_upperBound_ne_top {V : Type u} {graph : SimpleGraph V}
    {left right : MacNeilleLattice graph} {bound : LayeredVertex graph}
    (hBoundNeTop : bound ≠ LayeredVertex.top)
    (hBoundUpper : bound ∈ upperBounds (left.val ∪ right.val)) :
    left ⊔ right ≠ ⊤ := by
  intro hSupTop
  have hTopMem : LayeredVertex.top ∈ (left ⊔ right).val := by
    rw [hSupTop]
    exact Set.mem_univ _
  have hTopLe : LayeredVertex.top ≤ bound := hTopMem hBoundUpper
  exact hBoundNeTop (top_le_layered_iff.mp hTopLe)

theorem inf_ne_bot_of_mem_inter {V : Type u} {graph : SimpleGraph V}
    {left right : MacNeilleLattice graph} {node : LayeredVertex graph}
    (hNeBot : node ≠ LayeredVertex.bot)
    (hLeft : node ∈ left.val) (hRight : node ∈ right.val) :
    left ⊓ right ≠ ⊥ := by
  intro hInfBot
  have hMem : node ∈ (⊥ : MacNeilleLattice graph).val := by
    rw [← hInfBot]
    exact ⟨hLeft, hRight⟩
  exact hNeBot (Set.mem_singleton_iff.mp hMem)

end MacNeilleCompletion

section UniversalRealization

/-- The lower layer of `LayeredVertex graph`, consisting of all `LayeredVertex.lower pair`. -/
def lowerLayer {V : Type u} (graph : SimpleGraph V) : Set (LayeredVertex graph) :=
  Set.range LayeredVertex.lower

/-- Principal ideals `Iic a` are closed under `upperLowerClosure`. -/
theorem upperLowerClosure_Iic {V : Type u} {graph : SimpleGraph V}
    (pivot : LayeredVertex graph) :
    upperLowerClosure (Set.Iic pivot) = Set.Iic pivot := by
  apply Set.Subset.antisymm
  · intro node hNode
    have hPivotUpper : pivot ∈ upperBounds (Set.Iic pivot) := fun _ hLe => hLe
    exact hNode hPivotUpper
  · exact subset_upperLowerClosure _

/-- Canonical embedding of a vertex `vertex : V` into `MacNeilleLattice graph` as the principal
ideal generated by `LayeredVertex.mid vertex`. -/
def embedVertex {V : Type u} (graph : SimpleGraph V) (vertex : V) : MacNeilleLattice graph :=
  ⟨Set.Iic (LayeredVertex.mid vertex), upperLowerClosure_Iic (LayeredVertex.mid vertex)⟩

@[simp]
theorem mem_embedVertex_iff {V : Type u} {graph : SimpleGraph V}
    {vertex : V} {node : LayeredVertex graph} :
    node ∈ (embedVertex graph vertex).val ↔ node ≤ LayeredVertex.mid vertex :=
  Iff.rfl

theorem embedVertex_injective {V : Type u} (graph : SimpleGraph V) :
    Function.Injective (embedVertex graph) := by
  intro left right hEq
  have hMem : LayeredVertex.mid left ∈ (embedVertex graph right).val := by
    rw [← hEq]
    exact mem_embedVertex_iff.mpr le_rfl
  exact mid_le_mid_iff.mp (mem_embedVertex_iff.mp hMem)

theorem embedVertex_ne_bot {V : Type u} (graph : SimpleGraph V) (vertex : V) :
    embedVertex graph vertex ≠ ⊥ := by
  intro hEq
  have hMem : LayeredVertex.mid vertex ∈ ({LayeredVertex.bot} : Set (LayeredVertex graph)) := by
    change LayeredVertex.mid vertex ∈ (⊥ : MacNeilleLattice graph).val
    rw [← hEq]
    exact mem_embedVertex_iff.mpr le_rfl
  have hMidEqBot : LayeredVertex.mid vertex = LayeredVertex.bot := Set.mem_singleton_iff.mp hMem
  cases hMidEqBot

theorem embedVertex_ne_top {V : Type u} (graph : SimpleGraph V) (vertex : V) :
    embedVertex graph vertex ≠ ⊤ := by
  intro hEq
  have hTopMem : LayeredVertex.top ∈ (embedVertex graph vertex).val := by
    rw [hEq]
    exact Set.mem_univ _
  have hMidEqTop : LayeredVertex.mid vertex = LayeredVertex.top :=
    top_le_layered_iff.mp (mem_embedVertex_iff.mp hTopMem)
  cases hMidEqTop

/-- Every non-extremal element of `MacNeilleLattice graph` witnesses a `NonAdjPair graph`. -/
theorem nonempty_nonAdjPair_of_ne_extremal {V : Type u} {graph : SimpleGraph V}
    {elem : MacNeilleLattice graph} (hBot : elem ≠ ⊥) (hTop : elem ≠ ⊤) :
    Nonempty (NonAdjPair graph) := by
  obtain ⟨node, hNodeMem, hNodeNeBot⟩ := exists_ne_bot_of_ne_bot hBot
  cases node with
  | bot => exact (hNodeNeBot rfl).elim
  | lower pair => exact ⟨pair⟩
  | mid vertex => exact ⟨diagPair graph vertex⟩
  | upper pair => exact ⟨pair⟩
  | top => exact (hTop (eq_top_iff_top_mem.mpr hNodeMem)).elim

/-- **Master Closure Dichotomy**: every non-extremal element `elem` of `MacNeilleLattice graph` is
either `embedVertex graph vertex` for some `vertex : V`, or contained in `{bot} ∪ lowerLayer graph`,
or contains all of `lowerLayer graph`. -/
theorem masterClosureDichotomy {V : Type u} {graph : SimpleGraph V}
    {elem : MacNeilleLattice graph} (hBot : elem ≠ ⊥) :
    (∃ vertex : V, elem = embedVertex graph vertex) ∨
    elem.val ⊆ {LayeredVertex.bot} ∪ lowerLayer graph ∨
    lowerLayer graph ⊆ elem.val := by
  by_cases hLowerUpper : ∃ pair : NonAdjPair graph, LayeredVertex.lower pair ∈ upperBounds elem.val
  · rcases hLowerUpper with ⟨pair, hPairUpper⟩
    right
    left
    intro node hNode
    have hLe : node ≤ LayeredVertex.lower pair := hPairUpper hNode
    cases node with
    | bot => exact Or.inl rfl
    | lower witness => exact Or.inr ⟨witness, rfl⟩
    | mid _ => exact hLe.elim
    | upper _ => exact hLe.elim
    | top => exact hLe.elim
  · by_cases hMidUpper : ∃ vertex : V, LayeredVertex.mid vertex ∈ upperBounds elem.val
    · rcases hMidUpper with ⟨vertex, hMidUpper⟩
      by_cases hMidMem : LayeredVertex.mid vertex ∈ elem.val
      · left
        refine ⟨vertex, MacNeilleLattice.ext (Set.Subset.antisymm ?_ ?_)⟩
        · intro node hNode
          exact hMidUpper hNode
        · intro node hNodeLe
          exact mem_val_of_le hNodeLe hMidMem
      · right
        left
        intro node hNode
        have hLe : node ≤ LayeredVertex.mid vertex := hMidUpper hNode
        cases node with
        | bot => exact Or.inl rfl
        | lower witness => exact Or.inr ⟨witness, rfl⟩
        | mid other =>
          have hEq : other = vertex := mid_le_mid_iff.mp hLe
          subst hEq
          exact (hMidMem hNode).elim
        | upper _ => exact hLe.elim
        | top => exact hLe.elim
    · right
      right
      intro node hNode
      rcases hNode with ⟨pair, rfl⟩
      rw [← elem.property]
      intro bound hBound
      cases bound with
      | bot => exact (bot_notMem_upperBounds_of_ne_bot hBot hBound).elim
      | lower otherPair => exact (hLowerUpper ⟨otherPair, hBound⟩).elim
      | mid vertex => exact (hMidUpper ⟨vertex, hBound⟩).elim
      | upper otherPair => exact lower_le_upper pair otherPair
      | top => exact layered_le_top _

/-- Two embedded vertices are complements in `MacNeilleLattice graph` iff they are adjacent in
`graph`. -/
theorem isCompl_embedVertex_iff {V : Type u} (graph : SimpleGraph V) {left right : V} :
    IsCompl (embedVertex graph left) (embedVertex graph right) ↔ graph.Adj left right := by
  constructor
  · intro hCompl
    by_contra hNotAdj
    let pair : NonAdjPair graph := ⟨(left, right), hNotAdj⟩
    have hLeftMem : LayeredVertex.lower pair ∈ (embedVertex graph left).val :=
      Or.inl rfl
    have hRightMem : LayeredVertex.lower pair ∈ (embedVertex graph right).val :=
      Or.inr rfl
    have hInfNeBot : embedVertex graph left ⊓ embedVertex graph right ≠ ⊥ :=
      inf_ne_bot_of_mem_inter (fun h => by cases h) hLeftMem hRightMem
    exact hInfNeBot (disjoint_iff.mp hCompl.disjoint)
  · intro hAdj
    have hNe : left ≠ right := graph.ne_of_adj hAdj
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨?_, ?_⟩
    · apply eq_bot_iff_subset_bot.mpr
      intro node hNode
      rcases hNode with ⟨hLeftLe, hRightLe⟩
      cases node with
      | bot => exact Set.mem_singleton _
      | lower pair =>
        have hLeftEnd : left = pair.val.1 ∨ left = pair.val.2 := hLeftLe
        have hRightEnd : right = pair.val.1 ∨ right = pair.val.2 := hRightLe
        rcases hLeftEnd with hLeftFst | hLeftSnd <;>
          rcases hRightEnd with hRightFst | hRightSnd
        · exact (hNe (hLeftFst.trans hRightFst.symm)).elim
        · exact (pair.property (by rw [← hLeftFst, ← hRightSnd]; exact hAdj)).elim
        · exact (pair.property (by rw [← hRightFst, ← hLeftSnd]; exact hAdj.symm)).elim
        · exact (hNe (hLeftSnd.trans hRightSnd.symm)).elim
      | mid vertex =>
        have hEqLeft : vertex = left := mid_le_mid_iff.mp (mem_embedVertex_iff.mp hLeftLe)
        have hEqRight : vertex = right := mid_le_mid_iff.mp (mem_embedVertex_iff.mp hRightLe)
        exact (hNe (hEqLeft.symm.trans hEqRight)).elim
      | upper _ => exact hLeftLe.elim
      | top => exact hLeftLe.elim
    · apply eq_top_iff_top_mem.mpr
      intro bound hBound
      have hMidLeftLe : LayeredVertex.mid left ≤ bound :=
        hBound (Or.inl (mem_embedVertex_iff.mpr le_rfl))
      have hMidRightLe : LayeredVertex.mid right ≤ bound :=
        hBound (Or.inr (mem_embedVertex_iff.mpr le_rfl))
      cases bound with
      | bot => exact hMidLeftLe.elim
      | lower _ => exact hMidLeftLe.elim
      | mid vertex =>
        exact (hNe ((mid_le_mid_iff.mp hMidLeftLe).trans (mid_le_mid_iff.mp hMidRightLe).symm)).elim
      | upper pair =>
        have hLeftEnd : left = pair.val.1 ∨ left = pair.val.2 := hMidLeftLe
        have hRightEnd : right = pair.val.1 ∨ right = pair.val.2 := hMidRightLe
        rcases hLeftEnd with hLeftFst | hLeftSnd <;>
          rcases hRightEnd with hRightFst | hRightSnd
        · exact (hNe (hLeftFst.trans hRightFst.symm)).elim
        · exact (pair.property (by rw [← hLeftFst, ← hRightSnd]; exact hAdj)).elim
        · exact (pair.property (by rw [← hRightFst, ← hLeftSnd]; exact hAdj.symm)).elim
        · exact (hNe (hLeftSnd.trans hRightSnd.symm)).elim
      | top => exact le_rfl

/-- Every non-extremal element of `MacNeilleLattice graph` outside `Set.range (embedVertex graph)`
has no complement in `MacNeilleLattice graph`. -/
theorem not_isCompl_of_notMem_range_embedVertex {V : Type u} {graph : SimpleGraph V}
    {elem partner : MacNeilleLattice graph}
    (hElemBot : elem ≠ ⊥) (hElemTop : elem ≠ ⊤)
    (hNotRange : elem ∉ Set.range (embedVertex graph)) :
    ¬ IsCompl elem partner := by
  intro hCompl
  have hPartnerBot : partner ≠ ⊥ := by
    intro hEq
    subst hEq
    exact hElemTop (isCompl_bot_iff_eq_top.mp hCompl.symm)
  have hPartnerTop : partner ≠ ⊤ := by
    intro hEq
    subst hEq
    exact hElemBot (isCompl_top_iff_eq_bot.mp hCompl.symm)
  have hElemDich := masterClosureDichotomy hElemBot
  have hPartnerDich := masterClosureDichotomy hPartnerBot
  rcases hElemDich with ⟨vertex, hEq⟩ | hElemLow | hLowElem
  · exact hNotRange ⟨vertex, hEq.symm⟩
  · -- `elem.val ⊆ {bot} ∪ lowerLayer graph`
    obtain ⟨elemNode, hElemNodeMem, hElemNodeNeBot⟩ := exists_ne_bot_of_ne_bot hElemBot
    have hElemPair : ∃ pair : NonAdjPair graph, elemNode = LayeredVertex.lower pair := by
      rcases hElemLow hElemNodeMem with hIsBot | ⟨pair, hEq⟩
      · exact (hElemNodeNeBot (Set.mem_singleton_iff.mp hIsBot)).elim
      · exact ⟨pair, hEq.symm⟩
    rcases hElemPair with ⟨elemPair, hElemNodeEq⟩
    rcases hPartnerDich with ⟨vertex, hPartnerEq⟩ | hPartnerLow | hLowPartner
    · -- `partner = embedVertex graph vertex`
      let upperBound : LayeredVertex graph := LayeredVertex.upper (diagPair graph vertex)
      have hUpper : upperBound ∈ upperBounds (elem.val ∪ partner.val) := by
        intro node hNode
        rcases hNode with hNodeElem | hNodePartner
        · rcases hElemLow hNodeElem with hIsBot | ⟨pair, rfl⟩
          · rw [Set.mem_singleton_iff.mp hIsBot]
            exact bot_le_layered _
          · exact lower_le_upper pair (diagPair graph vertex)
        · rw [hPartnerEq] at hNodePartner
          exact le_trans hNodePartner (Or.inl rfl)
      exact sup_ne_top_of_upperBound_ne_top (by simp [upperBound]) hUpper
        (codisjoint_iff.mp hCompl.codisjoint)
    · -- `partner.val ⊆ {bot} ∪ lowerLayer graph`
      let upperBound : LayeredVertex graph := LayeredVertex.upper elemPair
      have hUpper : upperBound ∈ upperBounds (elem.val ∪ partner.val) := by
        intro node hNode
        rcases hNode with hNodeElem | hNodePartner
        · rcases hElemLow hNodeElem with hIsBot | ⟨pair, rfl⟩
          · rw [Set.mem_singleton_iff.mp hIsBot]
            exact bot_le_layered _
          · exact lower_le_upper pair elemPair
        · rcases hPartnerLow hNodePartner with hIsBot | ⟨pair, rfl⟩
          · rw [Set.mem_singleton_iff.mp hIsBot]
            exact bot_le_layered _
          · exact lower_le_upper pair elemPair
      exact sup_ne_top_of_upperBound_ne_top (by simp [upperBound]) hUpper
        (codisjoint_iff.mp hCompl.codisjoint)
    · -- `lowerLayer graph ⊆ partner.val`
      have hLowerMemElem : LayeredVertex.lower elemPair ∈ elem.val := by
        rw [← hElemNodeEq]
        exact hElemNodeMem
      have hLowerMemPartner : LayeredVertex.lower elemPair ∈ partner.val :=
        hLowPartner ⟨elemPair, rfl⟩
      exact inf_ne_bot_of_mem_inter (fun h => by cases h) hLowerMemElem hLowerMemPartner
        (disjoint_iff.mp hCompl.disjoint)
  · -- `lowerLayer graph ⊆ elem.val`
    rcases hPartnerDich with ⟨vertex, hPartnerEq⟩ | hPartnerLow | hLowPartner
    · -- `partner = embedVertex graph vertex`
      let pair : NonAdjPair graph := diagPair graph vertex
      have hMemElem : LayeredVertex.lower pair ∈ elem.val := hLowElem ⟨pair, rfl⟩
      have hMemPartner : LayeredVertex.lower pair ∈ partner.val := by
        rw [hPartnerEq]
        exact Or.inl rfl
      exact inf_ne_bot_of_mem_inter (fun h => by cases h) hMemElem hMemPartner
        (disjoint_iff.mp hCompl.disjoint)
    · -- `partner.val ⊆ {bot} ∪ lowerLayer graph`
      obtain ⟨partnerNode, hPartnerNodeMem, hPartnerNodeNeBot⟩ := exists_ne_bot_of_ne_bot hPartnerBot
      rcases hPartnerLow hPartnerNodeMem with hIsBot | ⟨pair, hEq⟩
      · exact (hPartnerNodeNeBot (Set.mem_singleton_iff.mp hIsBot)).elim
      · have hMemElem : LayeredVertex.lower pair ∈ elem.val := hLowElem ⟨pair, rfl⟩
        have hMemPartner : LayeredVertex.lower pair ∈ partner.val := by
          rw [hEq]
          exact hPartnerNodeMem
        exact inf_ne_bot_of_mem_inter (fun h => by cases h) hMemElem hMemPartner
          (disjoint_iff.mp hCompl.disjoint)
    · -- `lowerLayer graph ⊆ partner.val`
      obtain ⟨pair⟩ := nonempty_nonAdjPair_of_ne_extremal hElemBot hElemTop
      have hMemElem : LayeredVertex.lower pair ∈ elem.val := hLowElem ⟨pair, rfl⟩
      have hMemPartner : LayeredVertex.lower pair ∈ partner.val := hLowPartner ⟨pair, rfl⟩
      exact inf_ne_bot_of_mem_inter (fun h => by cases h) hMemElem hMemPartner
        (disjoint_iff.mp hCompl.disjoint)

/-- Adjacency between embedded vertices in `complementGraph (MacNeilleLattice graph)` matches
adjacency in `graph`. -/
theorem complementGraph_embedVertex_adj_iff {V : Type u} (graph : SimpleGraph V)
    {left right : V} :
    (complementGraph (MacNeilleLattice graph)).Adj
        (embedVertex graph left) (embedVertex graph right) ↔
      graph.Adj left right := by
  rw [complementGraph_adj_iff, isCompl_embedVertex_iff]

/-- Every neighbor of an embedded vertex in `complementGraph (MacNeilleLattice graph)` is also an
embedded vertex. -/
theorem mem_range_embedVertex_of_complementGraph_adj {V : Type u} {graph : SimpleGraph V}
    {src : V} {dst : MacNeilleLattice graph}
    (hAdj : (complementGraph (MacNeilleLattice graph)).Adj (embedVertex graph src) dst) :
    dst ∈ Set.range (embedVertex graph) := by
  have ⟨hDstBot, hDstTop⟩ :=
    ne_extremal_of_complementGraph_adj (embedVertex_ne_bot graph src)
      (embedVertex_ne_top graph src) hAdj
  by_contra hNotRange
  exact not_isCompl_of_notMem_range_embedVertex hDstBot hDstTop hNotRange hAdj.2.symm

/-- Every element reachable from `embedVertex graph src` in `complementGraph (MacNeilleLattice graph)`
lies in `Set.range (embedVertex graph)`. -/
theorem mem_range_embedVertex_of_reachable {V : Type u} {graph : SimpleGraph V}
    {src : V} {dst : MacNeilleLattice graph}
    (hReach : (complementGraph (MacNeilleLattice graph)).Reachable (embedVertex graph src) dst) :
    dst ∈ Set.range (embedVertex graph) := by
  obtain ⟨walk⟩ := hReach
  suffices ∀ {start finish : MacNeilleLattice graph},
      (complementGraph (MacNeilleLattice graph)).Walk start finish →
      start ∈ Set.range (embedVertex graph) →
      finish ∈ Set.range (embedVertex graph) by
    exact this walk ⟨src, rfl⟩
  intro start finish path hStart
  induction path with
  | nil => exact hStart
  | @cons head midNode tail hAdj _ ih =>
    rcases hStart with ⟨vertex, rfl⟩
    exact ih (mem_range_embedVertex_of_complementGraph_adj hAdj)

/-- Reachability in `graph` pushes forward along `embedVertex graph`. -/
theorem complementGraph_reachable_embedVertex {V : Type u} {graph : SimpleGraph V}
    {src dst : V} (hReach : graph.Reachable src dst) :
    (complementGraph (MacNeilleLattice graph)).Reachable
      (embedVertex graph src) (embedVertex graph dst) := by
  obtain ⟨walk⟩ := hReach
  induction walk with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons head midNode tail hAdj _ ih =>
    exact SimpleGraph.Reachable.trans
      (SimpleGraph.Adj.reachable ((complementGraph_embedVertex_adj_iff graph).mpr hAdj)) ih

/-- For a connected graph `graph` and any chosen `rootVertex : V`, the connected component of
`embedVertex graph rootVertex` in `complementGraph (MacNeilleLattice graph)` is isomorphic to
`graph`. -/
noncomputable def macNeilleComponentIso {V : Type u} (graph : SimpleGraph V)
    (hConn : graph.Connected) (rootVertex : V) :
    graph ≃g
      (complementGraph (MacNeilleLattice graph)).induce
        ((complementGraph (MacNeilleLattice graph)).connectedComponentMk
          (embedVertex graph rootVertex)).supp where
  toFun vertex :=
    ⟨embedVertex graph vertex,
      SimpleGraph.ConnectedComponent.eq.mpr
        (complementGraph_reachable_embedVertex (hConn vertex rootVertex))⟩
  invFun member :=
    Classical.choose
      (mem_range_embedVertex_of_reachable
        (SimpleGraph.ConnectedComponent.eq.mp member.property).symm)
  left_inv vertex := by
    apply embedVertex_injective graph
    exact Classical.choose_spec
      (mem_range_embedVertex_of_reachable
        (SimpleGraph.ConnectedComponent.eq.mp
          (SimpleGraph.ConnectedComponent.eq.mpr
            (complementGraph_reachable_embedVertex (hConn vertex rootVertex)))).symm)
  right_inv member := by
    apply Subtype.ext
    exact Classical.choose_spec
      (mem_range_embedVertex_of_reachable
        (SimpleGraph.ConnectedComponent.eq.mp member.property).symm)
  map_rel_iff' := by
    intro left right
    exact complementGraph_embedVertex_adj_iff graph

/-- **Universal Connected-Component Realization Theorem**: every nonempty connected simple graph
`graph : SimpleGraph V` occurs as a non-extremal connected component of `complementGraph L` for a
complete bounded lattice `L` (which is finite whenever `Finite V`). -/
theorem exists_completeLattice_component_iso {V : Type u} (graph : SimpleGraph V)
    [Nonempty V] (hConn : graph.Connected) :
    ∃ (L : Type u) (_ : CompleteLattice L),
      (Finite V → Finite L) ∧
      ∃ root : L, root ≠ ⊥ ∧ root ≠ ⊤ ∧
        IsConnectedComponentIso graph ((complementGraph L).connectedComponentMk root) := by
  let rootVertex : V := Classical.arbitrary V
  refine ⟨MacNeilleLattice graph, inferInstance, fun _ => inferInstance,
    embedVertex graph rootVertex,
    embedVertex_ne_bot graph rootVertex,
    embedVertex_ne_top graph rootVertex, ?_⟩
  have ⟨hBotNotMem, hTopNotMem⟩ :=
    extremal_notMem_component_of_ne_extremal
      (embedVertex_ne_bot graph rootVertex)
      (embedVertex_ne_top graph rootVertex)
  exact ⟨hBotNotMem, hTopNotMem, ⟨macNeilleComponentIso graph hConn rootVertex⟩⟩

end UniversalRealization

end BoundedLatticeComplementGraphs
