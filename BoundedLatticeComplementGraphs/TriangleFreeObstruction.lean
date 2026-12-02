module

public import Mathlib.Tactic.Ring
public import BoundedLatticeComplementGraphs.ComplementGraph
public import BoundedLatticeComplementGraphs.UniversalRealization

/-!
# Triangle-Free Complement Obstruction for Bounded Lattices

This module proves the sharp structural obstruction dual to `UniversalRealization.lean`:

1. **Triangle-Free Comparability Theorem** (`nonExtremalComplementGraph_compl_adj_iff_comparable`):
   for any bounded lattice `L`, if `(nonExtremalComplementGraph L)ᶜ` is triangle-free, then two
   distinct non-extremal elements are non-complementary iff they are comparable in `L`. That is,
   `(nonExtremalComplementGraph L)ᶜ` coincides with the comparability graph of `(L \ {⊥, ⊤}, <)`.
2. **Odd-Cycle Obstruction** (`not_nonExtremalComplementGraph_iso_oddCycle_compl`):
   for every `halfLen ≥ 2`, the odd cycle `oddCycleGraph halfLen` of length `2 * halfLen + 1 ≥ 5`
   is triangle-free yet admits no transitive orientation (is not a comparability graph of any strict
   partial order). Consequently, no bounded lattice `L` satisfies
   `nonExtremalComplementGraph L ≃g (oddCycleGraph halfLen)ᶜ`.
3. **Sharp Separation at the Pentagon**:
   since `pentagonGraph := oddCycleGraph 2` is self-complementary (`pentagonGraphᶜ ≃g pentagonGraph`),
   no bounded lattice `L` has `nonExtremalComplementGraph L ≃g pentagonGraph`, even though
   `pentagonGraph` occurs as a non-extremal connected component of `complementGraph L` for a finite
   complete bounded lattice `L`.
-/

set_option autoImplicit false

@[expose] public section

namespace BoundedLatticeComplementGraphs

universe u v

section TriangleFreeCharacterization

/-- Triangle-freeness transfers across graph isomorphisms. -/
theorem IsTriangleFree.of_iso {W : Type u} {U : Type v}
    {source : SimpleGraph W} {target : SimpleGraph U}
    (iso : source ≃g target) (hFree : IsTriangleFree target) :
    IsTriangleFree source := by
  intro left mid right hLeftMid hMidRight hLeftRight
  exact hFree (iso left) (iso mid) (iso right)
    (iso.map_rel_iff.mpr hLeftMid)
    (iso.map_rel_iff.mpr hMidRight)
    (iso.map_rel_iff.mpr hLeftRight)

/-- Comparable distinct non-extremal elements of a bounded lattice are never complements, hence
are always adjacent in `(nonExtremalComplementGraph L)ᶜ`. -/
theorem nonExtremalComplementGraph_compl_adj_of_lt {L : Type u} [Lattice L] [BoundedOrder L]
    {small large : NonExtremal L} (hLt : small.val < large.val) :
    (nonExtremalComplementGraph L)ᶜ.Adj small large := by
  rw [nonExtremalComplementGraph_compl_adj_iff]
  refine ⟨fun hEq => (ne_of_lt hLt) (congrArg Subtype.val hEq), ?_⟩
  intro hCompl
  have hInfBot : small.val ⊓ large.val = ⊥ := disjoint_iff.mp hCompl.disjoint
  have hInfEq : small.val ⊓ large.val = small.val := inf_eq_left.mpr (le_of_lt hLt)
  exact small.property.1 (hInfEq.symm.trans hInfBot)

/-- **Triangle-Free Comparability Theorem**: for any bounded lattice `L`, if
`(nonExtremalComplementGraph L)ᶜ` is triangle-free, then two non-extremal elements are adjacent in
`(nonExtremalComplementGraph L)ᶜ` iff they are strictly comparable in `L`. -/
theorem nonExtremalComplementGraph_compl_adj_iff_comparable {L : Type u}
    [Lattice L] [BoundedOrder L]
    (hTriFree : IsTriangleFree (nonExtremalComplementGraph L)ᶜ)
    {left right : NonExtremal L} :
    (nonExtremalComplementGraph L)ᶜ.Adj left right ↔
      left.val < right.val ∨ right.val < left.val := by
  constructor
  · intro hAdj
    have ⟨hNe, hNotCompl⟩ := nonExtremalComplementGraph_compl_adj_iff.mp hAdj
    have hValNe : left.val ≠ right.val := Subtype.coe_ne_coe.mpr hNe
    by_contra hIncomp
    push Not at hIncomp
    have hNotLeftLe : ¬ left.val ≤ right.val := fun hLe =>
      hIncomp.1 (lt_of_le_of_ne hLe hValNe)
    have hNotRightLe : ¬ right.val ≤ left.val := fun hLe =>
      hIncomp.2 (lt_of_le_of_ne hLe hValNe.symm)
    rw [isCompl_iff, disjoint_iff, codisjoint_iff] at hNotCompl
    by_cases hMeet : left.val ⊓ right.val = ⊥
    · have hJoinNeTop : left.val ⊔ right.val ≠ ⊤ := fun hJoin => hNotCompl ⟨hMeet, hJoin⟩
      have hJoinNeBot : left.val ⊔ right.val ≠ ⊥ := by
        intro hJoinBot
        exact left.property.1 (bot_unique (le_sup_left.trans hJoinBot.le))
      let joinElem : NonExtremal L := ⟨left.val ⊔ right.val, hJoinNeBot, hJoinNeTop⟩
      have hLeftLtJoin : left.val < joinElem.val :=
        lt_of_le_of_ne le_sup_left (fun hEq => hNotRightLe (le_sup_right.trans hEq.symm.le))
      have hRightLtJoin : right.val < joinElem.val :=
        lt_of_le_of_ne le_sup_right (fun hEq => hNotLeftLe (le_sup_left.trans hEq.symm.le))
      exact hTriFree left right joinElem hAdj
        (nonExtremalComplementGraph_compl_adj_of_lt hRightLtJoin)
        (nonExtremalComplementGraph_compl_adj_of_lt hLeftLtJoin)
    · have hMeetNeTop : left.val ⊓ right.val ≠ ⊤ := by
        intro hMeetTop
        exact left.property.2 (top_unique (hMeetTop.symm.le.trans inf_le_left))
      let meetElem : NonExtremal L := ⟨left.val ⊓ right.val, hMeet, hMeetNeTop⟩
      have hMeetLtLeft : meetElem.val < left.val :=
        lt_of_le_of_ne inf_le_left (fun hEq => hNotLeftLe (hEq.symm.le.trans inf_le_right))
      have hMeetLtRight : meetElem.val < right.val :=
        lt_of_le_of_ne inf_le_right (fun hEq => hNotRightLe (hEq.symm.le.trans inf_le_left))
      exact hTriFree meetElem left right
        (nonExtremalComplementGraph_compl_adj_of_lt hMeetLtLeft)
        hAdj
        (nonExtremalComplementGraph_compl_adj_of_lt hMeetLtRight)
  · rintro (hLt | hGt)
    · exact nonExtremalComplementGraph_compl_adj_of_lt hLt
    · exact (nonExtremalComplementGraph_compl_adj_of_lt hGt).symm

end TriangleFreeCharacterization

section OddCycles

theorem zmod_natCast_ne_zero_of_lt {modulus val : ℕ}
    (hPos : 0 < val) (hLt : val < modulus) :
    (val : ZMod modulus) ≠ 0 := by
  intro hZero
  have hDvd : modulus ∣ val := (ZMod.natCast_eq_zero_iff val modulus).mp hZero
  exact absurd (Nat.le_of_dvd hPos hDvd) (not_le_of_gt hLt)

theorem zmod_unit_ne_zero {halfLen : ℕ} (hLen : 1 ≤ halfLen) :
    (1 : OddCycleVertex halfLen) ≠ 0 := by
  have hCast := zmod_natCast_ne_zero_of_lt (modulus := 2 * halfLen + 1) (val := 1)
    (by omega) (by omega)
  simpa using hCast

theorem zmod_triple_ne_zero {halfLen : ℕ} (hLen : 2 ≤ halfLen) :
    (3 : OddCycleVertex halfLen) ≠ 0 := by
  have hCast := zmod_natCast_ne_zero_of_lt (modulus := 2 * halfLen + 1) (val := 3)
    (by omega) (by omega)
  simpa using hCast

theorem zmod_double_ne_unit {halfLen : ℕ} (hLen : 2 ≤ halfLen) :
    (2 : OddCycleVertex halfLen) ≠ 1 := by
  intro hEq
  have hUnitZero : (1 : OddCycleVertex halfLen) = 0 := by
    have hSub := congrArg (fun val => val - (1 : OddCycleVertex halfLen)) hEq
    simpa [show (2 : OddCycleVertex halfLen) - 1 = 1 by ring] using hSub
  exact zmod_unit_ne_zero (by omega) hUnitZero

theorem zmod_double_ne_neg_unit {halfLen : ℕ} (hLen : 2 ≤ halfLen) :
    (2 : OddCycleVertex halfLen) ≠ -1 := by
  intro hEq
  have hTripleZero : (3 : OddCycleVertex halfLen) = 0 := by
    have hAdd := congrArg (fun val => val + (1 : OddCycleVertex halfLen)) hEq
    simpa [show (2 : OddCycleVertex halfLen) + 1 = 3 by ring] using hAdd
  exact zmod_triple_ne_zero hLen hTripleZero

theorem oddCycleGraph_adj_succ {halfLen : ℕ} (hLen : 1 ≤ halfLen) (idx : ℕ) :
    (oddCycleGraph halfLen).Adj
      (idx : OddCycleVertex halfLen) ((idx + 1 : ℕ) : OddCycleVertex halfLen) := by
  have hDiff : ((idx + 1 : ℕ) : OddCycleVertex halfLen) - (idx : OddCycleVertex halfLen) = 1 := by
    push_cast
    ring
  refine ⟨?_, Or.inl hDiff⟩
  intro hEq
  have hZero : (1 : OddCycleVertex halfLen) = 0 := by
    rw [← hDiff, hEq, sub_self]
  exact zmod_unit_ne_zero hLen hZero

theorem oddCycleGraph_not_adj_skip {halfLen : ℕ} (hLen : 2 ≤ halfLen) (idx : ℕ) :
    ¬ (oddCycleGraph halfLen).Adj
      (idx : OddCycleVertex halfLen) ((idx + 2 : ℕ) : OddCycleVertex halfLen) := by
  intro hAdj
  have hDiff : ((idx + 2 : ℕ) : OddCycleVertex halfLen) - (idx : OddCycleVertex halfLen) = 2 := by
    push_cast
    ring
  have hRev : (idx : OddCycleVertex halfLen) - ((idx + 2 : ℕ) : OddCycleVertex halfLen) = -2 := by
    push_cast
    ring
  rcases hAdj.2 with hEdge | hEdgeRev
  · rw [hDiff] at hEdge
    exact zmod_double_ne_unit hLen hEdge
  · rw [hRev] at hEdgeRev
    exact zmod_double_ne_neg_unit hLen (neg_eq_iff_eq_neg.mp hEdgeRev)

/-- Every odd cycle `oddCycleGraph halfLen` with `halfLen ≥ 1` is connected. -/
theorem oddCycleGraph_connected {halfLen : ℕ} (hLen : 1 ≤ halfLen) :
    (oddCycleGraph halfLen).Connected := by
  have hReachNat : ∀ idx : ℕ,
      (oddCycleGraph halfLen).Reachable 0 (idx : OddCycleVertex halfLen) := by
    intro idx
    induction idx with
    | zero => exact SimpleGraph.Reachable.refl 0
    | succ prev ih =>
      exact SimpleGraph.Reachable.trans ih
        (SimpleGraph.Adj.reachable (oddCycleGraph_adj_succ hLen prev))
  have hReachAll : ∀ vertex : OddCycleVertex halfLen,
      (oddCycleGraph halfLen).Reachable 0 vertex := by
    intro vertex
    rw [← ZMod.natCast_zmod_val vertex]
    exact hReachNat vertex.val
  exact ⟨fun src dst => SimpleGraph.Reachable.trans (hReachAll src).symm (hReachAll dst)⟩

/-- The pentagon `pentagonGraph` is connected. -/
theorem pentagonGraph_connected : pentagonGraph.Connected :=
  oddCycleGraph_connected (by omega)

/-- Every odd cycle of length `2 * halfLen + 1 ≥ 5` (`halfLen ≥ 2`) is triangle-free. -/
theorem oddCycleGraph_isTriangleFree {halfLen : ℕ} (hLen : 2 ≤ halfLen) :
    IsTriangleFree (oddCycleGraph halfLen) := by
  intro left mid right hLeftMid hMidRight hLeftRight
  have hDoubleNeUnit := zmod_double_ne_unit hLen
  have hDoubleNeNegUnit := zmod_double_ne_neg_unit hLen
  have hDiffSum : right - left = (right - mid) + (mid - left) := by ring
  rcases hLeftMid.2 with hEdgeLeft | hEdgeLeftRev <;>
    rcases hMidRight.2 with hEdgeRight | hEdgeRightRev
  · have hSum : right - left = 2 := by
      rw [hDiffSum, hEdgeRight, hEdgeLeft]
      ring
    rcases hLeftRight.2 with hDirect | hDirectRev
    · exact hDoubleNeUnit (hSum.symm.trans hDirect)
    · have hNeg : right - left = -1 := by
        rw [← neg_sub, hDirectRev]
      exact hDoubleNeNegUnit (hSum.symm.trans hNeg)
  · have hEdgeRightNeg : right - mid = -1 := by
      rw [← neg_sub, hEdgeRightRev]
    have hEq : right - left = 0 := by
      rw [hDiffSum, hEdgeRightNeg, hEdgeLeft]
      ring
    exact hLeftRight.1 (sub_eq_zero.mp hEq).symm
  · have hEdgeLeftNeg : mid - left = -1 := by
      rw [← neg_sub, hEdgeLeftRev]
    have hEq : right - left = 0 := by
      rw [hDiffSum, hEdgeRight, hEdgeLeftNeg]
      ring
    exact hLeftRight.1 (sub_eq_zero.mp hEq).symm
  · have hEdgeLeftNeg : mid - left = -1 := by
      rw [← neg_sub, hEdgeLeftRev]
    have hEdgeRightNeg : right - mid = -1 := by
      rw [← neg_sub, hEdgeRightRev]
    have hSum : left - right = 2 := by
      have hNegSum : right - left = -2 := by
        rw [hDiffSum, hEdgeRightNeg, hEdgeLeftNeg]
        ring
      rw [← neg_sub, hNegSum]
      ring
    rcases hLeftRight.2 with hDirect | hDirectRev
    · have hNeg : left - right = -1 := by
        rw [← neg_sub, hDirect]
      exact hDoubleNeNegUnit (hSum.symm.trans hNeg)
    · exact hDoubleNeUnit (hSum.symm.trans hDirectRev)

/-- No odd cycle of length `2 * halfLen + 1 ≥ 5` (`halfLen ≥ 2`) is the comparability graph of a
transitive relation: edge orientations must alternate around the cycle, contradicting odd length. -/
theorem oddCycleGraph_not_comparability {halfLen : ℕ} (hLen : 2 ≤ halfLen)
    (strictLt : OddCycleVertex halfLen → OddCycleVertex halfLen → Prop)
    (hTrans : ∀ src mid dst, strictLt src mid → strictLt mid dst → strictLt src dst)
    (hComp : ∀ left right,
      (oddCycleGraph halfLen).Adj left right ↔ strictLt left right ∨ strictLt right left) :
    False := by
  have hAltFwd : ∀ idx : ℕ,
      strictLt (idx : OddCycleVertex halfLen) ((idx + 1 : ℕ) : OddCycleVertex halfLen) →
      strictLt ((idx + 2 : ℕ) : OddCycleVertex halfLen) ((idx + 1 : ℕ) : OddCycleVertex halfLen) := by
    intro idx hAsc
    rcases (hComp _ _).mp (oddCycleGraph_adj_succ (by omega) (idx + 1)) with hNextAsc | hNextDesc
    · exact (oddCycleGraph_not_adj_skip hLen idx
        ((hComp _ _).mpr (Or.inl (hTrans _ _ _ hAsc hNextAsc)))).elim
    · exact hNextDesc
  have hAltBwd : ∀ idx : ℕ,
      strictLt ((idx + 1 : ℕ) : OddCycleVertex halfLen) (idx : OddCycleVertex halfLen) →
      strictLt ((idx + 1 : ℕ) : OddCycleVertex halfLen) ((idx + 2 : ℕ) : OddCycleVertex halfLen) := by
    intro idx hDesc
    rcases (hComp _ _).mp (oddCycleGraph_adj_succ (by omega) (idx + 1)) with hNextAsc | hNextDesc
    · exact hNextAsc
    · exact (oddCycleGraph_not_adj_skip hLen idx
        ((hComp _ _).mpr (Or.inr (hTrans _ _ _ hNextDesc hDesc)))).elim
  have hWrap : ((2 * halfLen + 1 : ℕ) : OddCycleVertex halfLen) = (0 : OddCycleVertex halfLen) := by
    exact ZMod.natCast_self (2 * halfLen + 1)
  have hWrapNotAdj : ¬ (oddCycleGraph halfLen).Adj
      ((2 * halfLen : ℕ) : OddCycleVertex halfLen) (1 : OddCycleVertex halfLen) := by
    have hCast : ((2 * halfLen + 2 : ℕ) : OddCycleVertex halfLen) = (1 : OddCycleVertex halfLen) := by
      have hSplit : (2 * halfLen + 2 : ℕ) = (2 * halfLen + 1) + 1 := by omega
      rw [hSplit, Nat.cast_add, hWrap, zero_add, Nat.cast_one]
    rw [← hCast]
    exact oddCycleGraph_not_adj_skip hLen (2 * halfLen)
  rcases (hComp _ _).mp (oddCycleGraph_adj_succ (by omega) 0) with hInitAsc | hInitDesc
  · have hEvenAsc : ∀ count : ℕ,
        strictLt ((2 * count : ℕ) : OddCycleVertex halfLen)
          ((2 * count + 1 : ℕ) : OddCycleVertex halfLen) := by
      intro count
      induction count with
      | zero => simpa using hInitAsc
      | succ prev ih =>
        have hDesc := hAltFwd (2 * prev) ih
        have hNext := hAltBwd (2 * prev + 1) hDesc
        simpa [Nat.mul_succ, Nat.add_assoc] using hNext
    have hEndAsc : strictLt ((2 * halfLen : ℕ) : OddCycleVertex halfLen) 0 := by
      simpa [hWrap] using hEvenAsc halfLen
    have hInitAscOrigin : strictLt (0 : OddCycleVertex halfLen) (1 : OddCycleVertex halfLen) := by
      simpa using hInitAsc
    exact hWrapNotAdj ((hComp _ _).mpr (Or.inl (hTrans _ _ _ hEndAsc hInitAscOrigin)))
  · have hEvenDesc : ∀ count : ℕ,
        strictLt ((2 * count + 1 : ℕ) : OddCycleVertex halfLen)
          ((2 * count : ℕ) : OddCycleVertex halfLen) := by
      intro count
      induction count with
      | zero => simpa using hInitDesc
      | succ prev ih =>
        have hAsc := hAltBwd (2 * prev) ih
        have hNext := hAltFwd (2 * prev + 1) hAsc
        simpa [Nat.mul_succ, Nat.add_assoc] using hNext
    have hEndDesc : strictLt (0 : OddCycleVertex halfLen)
        ((2 * halfLen : ℕ) : OddCycleVertex halfLen) := by
      simpa [hWrap] using hEvenDesc halfLen
    have hInitDescOrigin : strictLt (1 : OddCycleVertex halfLen) (0 : OddCycleVertex halfLen) := by
      simpa using hInitDesc
    exact hWrapNotAdj ((hComp _ _).mpr (Or.inr (hTrans _ _ _ hInitDescOrigin hEndDesc)))

theorem pentagon_scale_diff_iff :
    ∀ diff : ZMod 5,
      (2 * diff ≠ 0 ∧ (2 * diff = 1 ∨ -(2 * diff) = 1)) ↔
      (diff ≠ 0 ∧ ¬ (diff ≠ 0 ∧ (diff = 1 ∨ -diff = 1))) := by
  decide

/-- The pentagon `pentagonGraph` is self-complementary via multiplication by `2` in `ZMod 5`. -/
def pentagonGraphComplIsoSelf : pentagonGraphᶜ ≃g pentagonGraph where
  toFun vertex := 2 * vertex
  invFun vertex := 3 * vertex
  left_inv vertex := by
    have hInvProd : (3 : OddCycleVertex 2) * 2 = 1 := by decide
    calc 3 * (2 * vertex) = (3 * 2) * vertex := by ring
      _ = 1 * vertex := by rw [hInvProd]
      _ = vertex := one_mul vertex
  right_inv vertex := by
    have hInvProd : (2 : OddCycleVertex 2) * 3 = 1 := by decide
    calc 2 * (3 * vertex) = (2 * 3) * vertex := by ring
      _ = 1 * vertex := by rw [hInvProd]
      _ = vertex := one_mul vertex
  map_rel_iff' := by
    intro left right
    have hDiff : ∃ diff : OddCycleVertex 2, right = left + diff := ⟨right - left, by ring⟩
    rcases hDiff with ⟨diff, rfl⟩
    have hEquiv :
        (2 * left ≠ 2 * (left + diff) ∧
          (2 * (left + diff) - 2 * left = 1 ∨ 2 * left - 2 * (left + diff) = 1)) ↔
        (left ≠ left + diff ∧
          ¬ (left ≠ left + diff ∧ ((left + diff) - left = 1 ∨ left - (left + diff) = 1))) := by
      have hSubLeft : (left + diff) - left = diff := by ring
      have hSubRight : left - (left + diff) = -diff := by ring
      have hScaledLeft : 2 * (left + diff) - 2 * left = 2 * diff := by ring
      have hScaledRight : 2 * left - 2 * (left + diff) = -(2 * diff) := by ring
      have hNeDiff : left ≠ left + diff ↔ diff ≠ 0 := by
        constructor
        · intro hNe hZero
          apply hNe
          rw [hZero, add_zero]
        · intro hNe hEq
          apply hNe
          have hSub := congrArg (fun val => val - left) hEq
          simpa using hSub.symm
      have hNeScaled : 2 * left ≠ 2 * (left + diff) ↔ 2 * diff ≠ 0 := by
        constructor
        · intro hNe hZero
          apply hNe
          have hExpand : 2 * (left + diff) = 2 * left + 2 * diff := by ring
          rw [hExpand, hZero, add_zero]
        · intro hNe hEq
          apply hNe
          have hSub := congrArg (fun val => val - 2 * left) hEq
          have hSimpl : 2 * (left + diff) - 2 * left = 2 * diff := by ring
          rw [sub_self, hSimpl] at hSub
          exact hSub.symm
      rw [hSubLeft, hSubRight, hScaledLeft, hScaledRight, hNeDiff, hNeScaled]
      exact pentagon_scale_diff_iff diff
    exact hEquiv

/-- **Sharp Odd-Cycle Complement Obstruction**: for every `halfLen ≥ 2`, no bounded lattice `L`
has `nonExtremalComplementGraph L` isomorphic to `(oddCycleGraph halfLen)ᶜ`. -/
theorem not_nonExtremalComplementGraph_iso_oddCycle_compl {L : Type u}
    [Lattice L] [BoundedOrder L] {halfLen : ℕ} (hLen : 2 ≤ halfLen) :
    ¬ Nonempty (nonExtremalComplementGraph L ≃g (oddCycleGraph halfLen)ᶜ) := by
  rintro ⟨iso⟩
  let complIso : (nonExtremalComplementGraph L)ᶜ ≃g oddCycleGraph halfLen :=
    { toEquiv := iso.toEquiv
      map_rel_iff' := by
        intro left right
        simp only [SimpleGraph.compl_adj]
        have hMap := iso.map_rel_iff (a := left) (b := right)
        simp only [SimpleGraph.compl_adj] at hMap
        constructor
        · intro hAdj
          have hNe : left ≠ right := by
            intro hEq
            subst hEq
            exact (oddCycleGraph halfLen).loopless.irrefl (iso.toEquiv left) hAdj
          exact ⟨hNe, fun hOrig => (hMap.mpr hOrig).2 hAdj⟩
        · rintro ⟨hNe, hNotOrig⟩
          by_contra hNotAdj
          have hIsoNe : iso left ≠ iso right := fun hEq => hNe (iso.injective hEq)
          exact hNotOrig (hMap.mp ⟨hIsoNe, hNotAdj⟩) }
  have hTriFree : IsTriangleFree (nonExtremalComplementGraph L)ᶜ :=
    IsTriangleFree.of_iso complIso (oddCycleGraph_isTriangleFree hLen)
  let strictLt : OddCycleVertex halfLen → OddCycleVertex halfLen → Prop :=
    fun left right => (complIso.symm left).val < (complIso.symm right).val
  have hTrans : ∀ src mid dst, strictLt src mid → strictLt mid dst → strictLt src dst :=
    fun _ _ _ hSrcMid hMidDst => lt_trans hSrcMid hMidDst
  have hComp : ∀ left right,
      (oddCycleGraph halfLen).Adj left right ↔ strictLt left right ∨ strictLt right left := by
    intro left right
    calc (oddCycleGraph halfLen).Adj left right
        ↔ (nonExtremalComplementGraph L)ᶜ.Adj (complIso.symm left) (complIso.symm right) :=
          complIso.symm.map_rel_iff.symm
      _ ↔ (complIso.symm left).val < (complIso.symm right).val ∨
            (complIso.symm right).val < (complIso.symm left).val :=
          nonExtremalComplementGraph_compl_adj_iff_comparable hTriFree
  exact oddCycleGraph_not_comparability hLen strictLt hTrans hComp

/-- No bounded lattice `L` has `nonExtremalComplementGraph L` isomorphic to the pentagon `C_5`. -/
theorem not_nonExtremalComplementGraph_iso_pentagon {L : Type u}
    [Lattice L] [BoundedOrder L] :
    ¬ Nonempty (nonExtremalComplementGraph L ≃g pentagonGraph) := by
  rintro ⟨iso⟩
  exact not_nonExtremalComplementGraph_iso_oddCycle_compl (L := L) (halfLen := 2) (by omega)
    ⟨iso.trans pentagonGraphComplIsoSelf.symm⟩

/-- **Explicit Pentagon Component Realization**: there exists a finite complete bounded lattice
`L` and a non-extremal vertex `root : L` whose connected component in `complementGraph L` is
isomorphic to the pentagon `C_5`. -/
theorem exists_finite_boundedLattice_pentagon_component :
    ∃ (L : Type) (_ : CompleteLattice L) (_ : Finite L) (root : L),
      root ≠ ⊥ ∧ root ≠ ⊤ ∧
        IsConnectedComponentIso pentagonGraph ((complementGraph L).connectedComponentMk root) := by
  obtain ⟨L, instLat, hFin, root, hBot, hTop, hIso⟩ :=
    exists_completeLattice_component_iso pentagonGraph pentagonGraph_connected
  exact ⟨L, instLat, hFin inferInstance, root, hBot, hTop, hIso⟩

end OddCycles

end BoundedLatticeComplementGraphs
