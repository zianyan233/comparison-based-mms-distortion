import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-!
# Comparison-Based MMS Distortion and Query Complexity

End-to-end Lean 4 formalization accompanying the paper on comparison-based
maximin share (MMS) distortion and EF1/PROP1 query complexity.
-/

namespace CompMMS

abbrev Valuation (n m : ℕ) := Fin n → Fin m → ℝ
abbrev Allocation (n m : ℕ) := Fin m → Fin n
abbrev Ranking (n m : ℕ) := Fin n → Finset (Fin m) → Finset (Fin m) → Prop

def Nonneg {n m : ℕ} (v : Valuation n m) : Prop :=
  ∀ i e, 0 ≤ v i e

def bundle {n m : ℕ} (A : Allocation n m) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun e => A e = j

def bundleSum {m : ℕ} (c : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  ∑ e ∈ S, c e

def bundleValue {n m : ℕ} (v : Valuation n m) (i : Fin n)
    (A : Allocation n m) (j : Fin n) : ℝ :=
  bundleSum (v i) (bundle A j)

theorem bundleSum_nonneg {m : ℕ} {c : Fin m → ℝ} (hc : ∀ e, 0 ≤ c e)
    (S : Finset (Fin m)) : 0 ≤ bundleSum c S :=
  Finset.sum_nonneg fun e _ => hc e

theorem bundleValue_nonneg {n m : ℕ} {v : Valuation n m} (hv : Nonneg v)
    (i : Fin n) (A : Allocation n m) (j : Fin n) : 0 ≤ bundleValue v i A j :=
  bundleSum_nonneg (hv i) (bundle A j)

theorem sum_bundles {n m : ℕ} {R : Type*} [AddCommMonoid R] (w : Fin m → R)
    (A : Allocation n m) : ∑ j : Fin n, ∑ e ∈ bundle A j, w e = ∑ e : Fin m, w e := by
  simp only [bundle, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

noncomputable def goodsMMS {n m : ℕ} (v : Valuation n m) (i : Fin n) : ℝ :=
  ⨆ A : Allocation n m, ⨅ j : Fin n, bundleValue v i A j

noncomputable def choresMMS {n m : ℕ} (v : Valuation n m) (i : Fin n) : ℝ :=
  ⨅ A : Allocation n m, ⨆ j : Fin n, bundleValue v i A j

theorem goodsMMS_nonneg {n m : ℕ} [NeZero n] {v : Valuation n m} (hv : Nonneg v)
    (i : Fin n) : 0 ≤ goodsMMS v i := by
  unfold goodsMMS
  have hA : Allocation n m := fun _ => 0
  have hi : 0 ≤ ⨅ j : Fin n, bundleValue v i hA j :=
    le_ciInf fun j => bundleValue_nonneg hv i hA j
  exact hi.trans (le_ciSup (f := fun A : Allocation n m => ⨅ j : Fin n, bundleValue v i A j)
    (Finite.bddAbove_range _) hA)

theorem choresMMS_nonneg {n m : ℕ} [NeZero n] {v : Valuation n m} (hv : Nonneg v)
    (i : Fin n) : 0 ≤ choresMMS v i := by
  unfold choresMMS
  refine le_ciInf fun A => ?_
  exact (bundleValue_nonneg hv i A 0).trans
    (le_ciSup (f := fun j : Fin n => bundleValue v i A j) (Finite.bddAbove_range _) 0)

theorem exists_choresMMS_partition {n m : ℕ} [NeZero n] (v : Valuation n m) (i : Fin n) :
    ∃ P : Allocation n m, (⨆ j : Fin n, bundleValue v i P j) = choresMMS v i := by
  unfold choresMMS
  exact exists_eq_ciInf_of_finite

theorem exists_goodsMMS_partition {n m : ℕ} [NeZero n] (v : Valuation n m) (i : Fin n) :
    ∃ P : Allocation n m, (⨅ j : Fin n, bundleValue v i P j) = goodsMMS v i := by
  unfold goodsMMS
  exact exists_eq_ciSup_of_finite

theorem choresMMS_le_max {n m : ℕ} [NeZero n] (v : Valuation n m) (i : Fin n)
    (P : Allocation n m) : choresMMS v i ≤ ⨆ j : Fin n, bundleValue v i P j :=
  ciInf_le (Finite.bddBelow_range _) P

theorem min_le_goodsMMS {n m : ℕ} [NeZero n] (v : Valuation n m) (i : Fin n)
    (P : Allocation n m) : (⨅ j : Fin n, bundleValue v i P j) ≤ goodsMMS v i := by
  unfold goodsMMS
  exact le_ciSup (f := fun A : Allocation n m => ⨅ j : Fin n, bundleValue v i A j)
    (Finite.bddAbove_range _) P

theorem choresMMS_eq_zero_imp {n m : ℕ} [NeZero n] {v : Valuation n m} (hv : Nonneg v)
    {i : Fin n} (h0 : choresMMS v i = 0) : ∀ e, v i e = 0 := by
  obtain ⟨P, hP⟩ := exists_choresMMS_partition v i
  rw [h0] at hP
  have hsum : ∑ e : Fin m, v i e = 0 := by
    rw [← sum_bundles (v i) P]
    apply le_antisymm
    · calc
        ∑ j : Fin n, bundleValue v i P j ≤ ∑ _j : Fin n, (0 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← hP]
          exact le_ciSup (f := fun j : Fin n => bundleValue v i P j) (Finite.bddAbove_range _) j
        _ = 0 := by simp
    · exact Finset.sum_nonneg fun j _ => bundleValue_nonneg hv i P j
  intro e
  exact (Finset.sum_eq_zero_iff_of_nonneg fun e' _ => hv i e').mp hsum e (Finset.mem_univ e)

theorem equipartition_mms {n m : ℕ} [NeZero n] (v : Valuation n m) (i : Fin n)
    (P : Allocation n m) (u : ℝ) (h : ∀ j, bundleValue v i P j = u) :
    goodsMMS v i = u ∧ choresMMS v i = u := by
  have total (A : Allocation n m) :
      ∑ j : Fin n, bundleValue v i A j = ∑ _ : Fin n, u := by
    calc
      _ = ∑ e, v i e := sum_bundles _ _
      _ = ∑ j, bundleValue v i P j := (sum_bundles _ _).symm
      _ = _ := Finset.sum_congr rfl fun j _ => h j
  constructor
  · apply le_antisymm
    · apply ciSup_le
      intro A
      by_contra! hlt
      have hh (j : Fin n) : u < bundleValue v i A j :=
        hlt.trans_le (ciInf_le (Finite.bddBelow_range _) j)
      exact (ne_of_gt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun j _ => hh j))) (total A)
    · unfold goodsMMS
      exact (le_ciInf (fun j => (h j).ge)).trans
        (le_ciSup (f := fun A : Allocation n m => ⨅ j, bundleValue v i A j)
          (Finite.bddAbove_range _) P)
  · apply le_antisymm
    · unfold choresMMS
      exact (ciInf_le (Finite.bddBelow_range _) P).trans (ciSup_le (fun j => (h j).le))
    · apply le_ciInf
      intro A
      by_contra! hlt
      have hh (j : Fin n) : bundleValue v i A j < u :=
        (le_ciSup (f := fun j : Fin n => bundleValue v i A j) (Finite.bddAbove_range _) j).trans_lt hlt
      exact (ne_of_lt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun j _ => hh j))) (total A)

/-! ### Comparison Equivalence Classes, Acceptability, and Distortion -/

def inducesRanking {n m : ℕ} (v : Valuation n m) : Ranking n m :=
  fun i X Y => bundleSum (v i) X ≤ bundleSum (v i) Y

def SameRanking {n m : ℕ} (u v : Valuation n m) : Prop :=
  inducesRanking u = inducesRanking v

theorem sameRanking_iff {n m : ℕ} (u v : Valuation n m) :
    SameRanking u v ↔ ∀ i X Y, bundleSum (u i) X ≤ bundleSum (u i) Y ↔
      bundleSum (v i) X ≤ bundleSum (v i) Y := by
  constructor
  · intro h i X Y
    have := congrFun (congrFun (congrFun h i) X) Y
    exact eq_iff_iff.mp this
  · intro h
    funext i X Y
    exact propext (h i X Y)

def CompatClass {n m : ℕ} (R : Ranking n m) : Set (Valuation n m) :=
  {v | Nonneg v ∧ inducesRanking v = R}

def Realizable {n m : ℕ} (R : Ranking n m) : Prop :=
  (CompatClass R).Nonempty

def choresAcceptable {n m : ℕ} (v : Valuation n m) (q : ℝ) (A : Allocation n m) : Prop :=
  ∀ i, bundleValue v i A i ≤ q * choresMMS v i

def goodsAcceptable {n m : ℕ} (v : Valuation n m) (q : ℝ) (A : Allocation n m) : Prop :=
  ∀ i, goodsMMS v i ≤ q * bundleValue v i A i

noncomputable def choresBundleLoss {m : ℕ} (c : Fin m → ℝ) (mu : ℝ)
    (S : Finset (Fin m)) : ℝ :=
  if mu ≤ 0 then 1 else max 1 (bundleSum c S / mu)

noncomputable def choresLoss {n m : ℕ} [NeZero n] (A : Allocation n m)
    (v : Valuation n m) : ℝ :=
  ⨆ i : Fin n, choresBundleLoss (v i) (choresMMS v i) (bundle A i)

noncomputable def choresAlphaOpt {n m : ℕ} [NeZero n] (v : Valuation n m) : ℝ :=
  ⨅ A : Allocation n m, choresLoss A v

theorem one_le_choresBundleLoss {m : ℕ} (c : Fin m → ℝ) (mu : ℝ) (S : Finset (Fin m)) :
    1 ≤ choresBundleLoss c mu S := by
  unfold choresBundleLoss
  split_ifs <;> simp

theorem one_le_choresLoss {n m : ℕ} [NeZero n] (A : Allocation n m) (v : Valuation n m) :
    1 ≤ choresLoss A v := by
  unfold choresLoss
  exact (one_le_choresBundleLoss (v 0) (choresMMS v 0) (bundle A 0)).trans
    (le_ciSup (f := fun i : Fin n => choresBundleLoss (v i) (choresMMS v i) (bundle A i))
      (Finite.bddAbove_range _) 0)

theorem one_le_choresAlphaOpt {n m : ℕ} [NeZero n] (v : Valuation n m) :
    1 ≤ choresAlphaOpt v :=
  le_ciInf fun A => one_le_choresLoss A v

theorem exists_choresAlphaOpt {n m : ℕ} [NeZero n] (v : Valuation n m) :
    ∃ A : Allocation n m, choresLoss A v = choresAlphaOpt v :=
  exists_eq_ciInf_of_finite

theorem choresLoss_le_iff {n m : ℕ} [NeZero n] {v : Valuation n m} (hv : Nonneg v)
    {q : ℝ} (hq : 1 ≤ q) (A : Allocation n m) :
    choresLoss A v ≤ q ↔ choresAcceptable v q A := by
  unfold choresLoss choresAcceptable
  constructor
  · intro h i
    have hi : choresBundleLoss (v i) (choresMMS v i) (bundle A i) ≤ q :=
      (le_ciSup (f := fun j : Fin n => choresBundleLoss (v j) (choresMMS v j) (bundle A j))
        (Finite.bddAbove_range _) i).trans h
    unfold choresBundleLoss at hi
    by_cases hmu : choresMMS v i ≤ 0
    · have h0 : choresMMS v i = 0 := le_antisymm hmu (choresMMS_nonneg hv i)
      have hzero := choresMMS_eq_zero_imp hv h0
      rw [h0, mul_zero]
      unfold bundleValue bundleSum
      simp [hzero]
    · simp only [hmu, ↓reduceIte] at hi
      have hpos : 0 < choresMMS v i := lt_of_not_ge hmu
      have hdiv : bundleValue v i A i / choresMMS v i ≤ q := (le_max_right _ _).trans hi
      exact (div_le_iff₀ hpos).mp hdiv
  · intro h
    refine ciSup_le fun i => ?_
    unfold choresBundleLoss
    split_ifs with hmu
    · exact hq
    · have hpos : 0 < choresMMS v i := lt_of_not_ge hmu
      exact max_le hq ((div_le_iff₀ hpos).mpr (h i))

/-! ### Goods reciprocal loss on `WithTop ℝ` via `Finset.sup'` / `Finset.inf'` -/

noncomputable def goodsAgentLoss {n m : ℕ} (v : Valuation n m) (A : Allocation n m)
    (i : Fin n) : WithTop ℝ :=
  if goodsMMS v i ≤ 0 then ((1 : ℝ) : WithTop ℝ)
  else if bundleValue v i A i ≤ 0 then ⊤
  else ((max 1 (goodsMMS v i / bundleValue v i A i) : ℝ) : WithTop ℝ)

noncomputable def goodsLoss {n m : ℕ} [NeZero n] (A : Allocation n m)
    (v : Valuation n m) : WithTop ℝ :=
  (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (goodsAgentLoss v A)

noncomputable def goodsAlphaOpt {n m : ℕ} [NeZero n] (v : Valuation n m) : WithTop ℝ :=
  (Finset.univ : Finset (Allocation n m)).inf' Finset.univ_nonempty (fun A => goodsLoss A v)

theorem one_le_goodsAgentLoss {n m : ℕ} (v : Valuation n m) (A : Allocation n m) (i : Fin n) :
    ((1 : ℝ) : WithTop ℝ) ≤ goodsAgentLoss v A i := by
  unfold goodsAgentLoss
  split_ifs
  · exact le_rfl
  · exact le_top
  · exact WithTop.coe_le_coe.mpr (le_max_left _ _)

theorem one_le_goodsLoss {n m : ℕ} [NeZero n] (A : Allocation n m) (v : Valuation n m) :
    ((1 : ℝ) : WithTop ℝ) ≤ goodsLoss A v :=
  (one_le_goodsAgentLoss v A 0).trans
    (Finset.le_sup' (goodsAgentLoss v A) (Finset.mem_univ (0 : Fin n)))

theorem one_le_goodsAlphaOpt {n m : ℕ} [NeZero n] (v : Valuation n m) :
    ((1 : ℝ) : WithTop ℝ) ≤ goodsAlphaOpt v :=
  Finset.le_inf' Finset.univ_nonempty _ fun A _ => one_le_goodsLoss A v

theorem goodsLoss_le_iff {n m : ℕ} [NeZero n] {v : Valuation n m} (hv : Nonneg v)
    {q : ℝ} (hq : 1 ≤ q) (A : Allocation n m) :
    goodsLoss A v ≤ (q : WithTop ℝ) ↔ goodsAcceptable v q A := by
  unfold goodsLoss goodsAcceptable
  rw [Finset.sup'_le_iff]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    unfold goodsAgentLoss at hi
    by_cases hmu : goodsMMS v i ≤ 0
    · have h0 : goodsMMS v i = 0 := le_antisymm hmu (goodsMMS_nonneg hv i)
      rw [h0]
      exact mul_nonneg (zero_le_one.trans hq) (bundleValue_nonneg hv i A i)
    · simp only [hmu, ↓reduceIte] at hi
      by_cases hval : bundleValue v i A i ≤ 0
      · simp only [hval, ↓reduceIte] at hi
        exact absurd hi (not_le_of_gt (WithTop.coe_lt_top q))
      · simp only [hval, ↓reduceIte] at hi
        have hval_pos : 0 < bundleValue v i A i := lt_of_not_ge hval
        have hcoe : max 1 (goodsMMS v i / bundleValue v i A i) ≤ q :=
          WithTop.coe_le_coe.mp hi
        exact (div_le_iff₀ hval_pos).mp ((le_max_right _ _).trans hcoe)
  · intro h i _
    unfold goodsAgentLoss
    split_ifs with hmu hval
    · exact WithTop.coe_le_coe.mpr hq
    · have h0 := h i
      have hmul : q * bundleValue v i A i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hq) hval
      linarith
    · have hval_pos : 0 < bundleValue v i A i := lt_of_not_ge hval
      exact WithTop.coe_le_coe.mpr (max_le hq ((div_le_iff₀ hval_pos).mpr (h i)))

/-! ### Comparison-Based Deterministic Rules and Worst-Case Distortion -/

def Rule (n m : ℕ) := Ranking n m → Allocation n m

def ClassChoresDistortionAtMost {n m : ℕ} [NeZero n] (R : Ranking n m)
    (A : Allocation n m) (D : ℝ) : Prop :=
  ∀ v ∈ CompatClass R, choresLoss A v ≤ D * choresAlphaOpt v

def ClassChoresDistortionAtLeast {n m : ℕ} [NeZero n] (R : Ranking n m)
    (D : ℝ) : Prop :=
  ∀ A : Allocation n m, ∀ ε > 0, ∃ v ∈ CompatClass R,
    (D - ε) * choresAlphaOpt v < choresLoss A v

def ClassGoodsDistortionAtMost {n m : ℕ} [NeZero n] (R : Ranking n m)
    (A : Allocation n m) (D : ℝ) : Prop :=
  ∀ v ∈ CompatClass R, goodsLoss A v ≤ (D : WithTop ℝ) * goodsAlphaOpt v

def ClassGoodsDistortionAtLeast {n m : ℕ} [NeZero n] (R : Ranking n m)
    (D : ℝ) : Prop :=
  ∀ A : Allocation n m, ∀ ε > 0, ∃ v ∈ CompatClass R,
    ((D - ε : ℝ) : WithTop ℝ) * goodsAlphaOpt v < goodsLoss A v

/-! ### Observation 4.13, Threshold Lemma, and Row-Mixing Transfer -/

theorem observation_4_13_chores {n m : ℕ} [NeZero n] {u v : Valuation n m}
    (huv : SameRanking u v) (i : Fin n) :
    ∀ S : Finset (Fin m), bundleSum (u i) S ≤ choresMMS u i ↔
      bundleSum (v i) S ≤ choresMMS v i := by
  have hiff := (sameRanking_iff u v).mp huv i
  have key : ∀ (a b : Valuation n m), SameRanking a b →
      ∀ T : Finset (Fin m), (∃ P : Allocation n m, (∀ j, bundleSum (a i) (bundle P j) ≤ bundleSum (a i) T) ∧
        (∀ Q : Allocation n m, ∃ j, bundleSum (a i) T ≤ bundleSum (a i) (bundle Q j))) →
      bundleSum (b i) T = choresMMS b i := by
    intro a b hab T ⟨P, hP, hQ⟩
    have hab_i := (sameRanking_iff a b).mp hab i
    apply le_antisymm
    · refine le_ciInf fun Q => ?_
      obtain ⟨j, hj⟩ := hQ Q
      exact ((hab_i T (bundle Q j)).mp hj).trans
        (le_ciSup (f := fun k : Fin n => bundleValue b i Q k) (Finite.bddAbove_range _) j)
    · refine (ciInf_le (Finite.bddBelow_range _) P).trans ?_
      refine ciSup_le fun j => (hab_i (bundle P j) T).mp (hP j)
  obtain ⟨P, hP⟩ := exists_choresMMS_partition u i
  obtain ⟨j0, hj0⟩ := exists_eq_ciSup_of_finite (f := fun j => bundleValue u i P j)
  let T := bundle P j0
  have hT_u : bundleSum (u i) T = choresMMS u i := by
    change bundleValue u i P j0 = choresMMS u i
    rw [hj0, hP]
  have hchar : (∃ P' : Allocation n m, (∀ j, bundleSum (u i) (bundle P' j) ≤ bundleSum (u i) T) ∧
      (∀ Q : Allocation n m, ∃ j, bundleSum (u i) T ≤ bundleSum (u i) (bundle Q j))) := by
    refine ⟨P, fun j => ?_, fun Q => ?_⟩
    · rw [hT_u, ← hP]
      exact le_ciSup (f := fun k : Fin n => bundleValue u i P k) (Finite.bddAbove_range _) j
    · by_contra! hlt
      have hmax : (⨆ j, bundleValue u i Q j) < choresMMS u i := by
        obtain ⟨jmax, hjmax⟩ := exists_eq_ciSup_of_finite (f := fun j => bundleValue u i Q j)
        rw [← hjmax, ← hT_u]
        exact hlt jmax
      exact (not_le_of_gt hmax) (choresMMS_le_max u i Q)
  have hT_v : bundleSum (v i) T = choresMMS v i := key u v huv T hchar
  intro S
  rw [← hT_u, ← hT_v]
  exact hiff S T

theorem observation_4_13_goods {n m : ℕ} [NeZero n] {u v : Valuation n m}
    (huv : SameRanking u v) (i : Fin n) :
    ∀ S : Finset (Fin m), goodsMMS u i ≤ bundleSum (u i) S ↔
      goodsMMS v i ≤ bundleSum (v i) S := by
  have hiff := (sameRanking_iff u v).mp huv i
  have key : ∀ (a b : Valuation n m), SameRanking a b →
      ∀ T : Finset (Fin m), (∃ P : Allocation n m, (∀ j, bundleSum (a i) T ≤ bundleSum (a i) (bundle P j)) ∧
        (∀ Q : Allocation n m, ∃ j, bundleSum (a i) (bundle Q j) ≤ bundleSum (a i) T)) →
      bundleSum (b i) T = goodsMMS b i := by
    intro a b hab T ⟨P, hP, hQ⟩
    have hab_i := (sameRanking_iff a b).mp hab i
    apply le_antisymm
    · refine (le_ciInf fun j => (hab_i T (bundle P j)).mp (hP j)).trans ?_
      unfold goodsMMS
      exact le_ciSup (f := fun A : Allocation n m => ⨅ j : Fin n, bundleValue b i A j)
        (Finite.bddAbove_range _) P
    · refine ciSup_le fun Q => ?_
      obtain ⟨j, hj⟩ := hQ Q
      exact (ciInf_le (f := fun k : Fin n => bundleValue b i Q k) (Finite.bddBelow_range _) j).trans
        ((hab_i (bundle Q j) T).mp hj)
  obtain ⟨P, hP⟩ := exists_goodsMMS_partition u i
  obtain ⟨j0, hj0⟩ := exists_eq_ciInf_of_finite (f := fun j => bundleValue u i P j)
  let T := bundle P j0
  have hT_u : bundleSum (u i) T = goodsMMS u i := by
    change bundleValue u i P j0 = goodsMMS u i
    rw [hj0, hP]
  have hchar : (∃ P' : Allocation n m, (∀ j, bundleSum (u i) T ≤ bundleSum (u i) (bundle P' j)) ∧
      (∀ Q : Allocation n m, ∃ j, bundleSum (u i) (bundle Q j) ≤ bundleSum (u i) T)) := by
    refine ⟨P, fun j => ?_, fun Q => ?_⟩
    · rw [hT_u, ← hP]
      exact ciInf_le (Finite.bddBelow_range _) j
    · by_contra! hlt
      have hmin : goodsMMS u i < ⨅ j, bundleValue u i Q j := by
        obtain ⟨jmin, hjmin⟩ := exists_eq_ciInf_of_finite (f := fun j => bundleValue u i Q j)
        rw [← hjmin, ← hT_u]
        exact hlt jmin
      exact (not_le_of_gt hmin) (min_le_goodsMMS u i Q)
  have hT_v : bundleSum (v i) T = goodsMMS v i := key u v huv T hchar
  intro S
  rw [← hT_u, ← hT_v]
  exact hiff T S

/-- Helper: combining row `i` from `rowProfile i ∈ F` preserves `CompatClass R`. -/
def mixRows {n m : ℕ} (rowProfile : Fin n → Valuation n m) : Valuation n m :=
  fun i => rowProfile i i

theorem mixRows_mem_compat {n m : ℕ} {R : Ranking n m}
    (rowProfile : Fin n → Valuation n m)
    (hmem : ∀ i, rowProfile i ∈ CompatClass R) :
    mixRows rowProfile ∈ CompatClass R := by
  refine ⟨fun i e => (hmem i).1 i e, ?_⟩
  funext i X Y
  have := (hmem i).2
  exact congrFun (congrFun (congrFun this i) X) Y

/-- In any finite weak order, a nonempty collection of downward-closed subsets
    has a minimum element under `⊆`. -/
private theorem exists_min_segment {α : Type*} [Fintype α]
    (le : α → α → Prop)
    (htot : ∀ x y, le x y ∨ le y x)
    {ι : Type*} (hne : Nonempty ι)
    (S : ι → Finset α)
    (hdown : ∀ k x y, le x y → y ∈ S k → x ∈ S k) :
    ∃ k0 : ι, ∀ k : ι, S k0 ⊆ S k := by
  classical
  let segs : Finset (Finset α) := Finset.univ.filter fun A => ∃ k : ι, S k = A
  obtain ⟨k_any⟩ := hne
  have hsegs_ne : segs.Nonempty := ⟨S k_any, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k_any, rfl⟩⟩
  obtain ⟨A0, hA0_mem, hA0_min⟩ := segs.exists_min_image Finset.card hsegs_ne
  obtain ⟨k0, hk0⟩ := (Finset.mem_filter.mp hA0_mem).2
  refine ⟨k0, fun k => ?_⟩
  have hk_mem : S k ∈ segs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, rfl⟩
  have hcard : (S k0).card ≤ (S k).card := by
    rw [hk0]
    exact hA0_min (S k) hk_mem
  intro x hx
  by_contra hnx
  have hsub : S k ⊂ S k0 := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun y hy => ?_, fun heq => hnx (heq ▸ hx)⟩
    rcases htot x y with hxy | hyx
    · exact absurd (hdown k x y hxy hy) hnx
    · exact hdown k0 y x hyx hx
  exact (not_lt_of_ge hcard) (Finset.card_lt_card hsub)

theorem row_mixing_chores {n m : ℕ} [NeZero n] {R : Ranking n m}
    (F : Set (Valuation n m)) (hF_sub : F ⊆ CompatClass R) (hF_ne : F.Nonempty)
    (q : ℝ) :
    ∃ J0 ∈ CompatClass R, (∀ i, ∃ v ∈ F, J0 i = v i) ∧
      ∀ A : Allocation n m, choresAcceptable J0 q A ↔ ∀ v ∈ F, choresAcceptable v q A := by
  classical
  have htot : ∀ i (X Y : Finset (Fin m)), R i X Y ∨ R i Y X := by
    intro i X Y
    obtain ⟨v0, hv0⟩ := hF_ne
    have hvR := (hF_sub hv0).2
    rw [← hvR]
    exact le_total (bundleSum (v0 i) X) (bundleSum (v0 i) Y)
  have hdown : ∀ (i : Fin n) (v : F) (X Y : Finset (Fin m)),
      R i X Y → bundleSum (v.1 i) Y ≤ q * choresMMS v.1 i →
      bundleSum (v.1 i) X ≤ q * choresMMS v.1 i := by
    intro i v X Y hXY hY
    have hvR := (hF_sub v.2).2
    rw [← hvR] at hXY
    exact hXY.trans hY
  have hseg : ∀ i : Fin n, ∃ v0 : F, ∀ v : F,
      (Finset.univ.filter fun S => bundleSum (v0.1 i) S ≤ q * choresMMS v0.1 i) ⊆
      (Finset.univ.filter fun S => bundleSum (v.1 i) S ≤ q * choresMMS v.1 i) := by
    intro i
    obtain ⟨v_any, hv_any⟩ := hF_ne
    exact exists_min_segment (R i) (htot i) ⟨⟨v_any, hv_any⟩⟩
      (fun v : F => Finset.univ.filter fun S => bundleSum (v.1 i) S ≤ q * choresMMS v.1 i)
      (fun v X Y hXY hY => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hdown i v X Y hXY (Finset.mem_filter.mp hY).2⟩)
  choose rowChoice hrowChoice using hseg
  let J0 : Valuation n m := mixRows fun i => (rowChoice i).1
  have hJ0_compat : J0 ∈ CompatClass R :=
    mixRows_mem_compat (fun i => (rowChoice i).1) fun i => hF_sub (rowChoice i).2
  have hJ0_mms : ∀ i, choresMMS J0 i = choresMMS (rowChoice i).1 i := by
    intro i
    simp only [choresMMS, bundleValue, J0, mixRows]
  refine ⟨J0, hJ0_compat, fun i => ⟨(rowChoice i).1, (rowChoice i).2, rfl⟩, fun A => ?_⟩
  constructor
  · intro hA v hv i
    have hsub := hrowChoice i ⟨v, hv⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ (bundle A i), ?_⟩)
    · exact (Finset.mem_filter.mp hsub).2
    · have hi := hA i
      dsimp only [bundleValue, J0, mixRows] at hi
      rw [← hJ0_mms i]
      exact hi
  · intro hA i
    have hi := hA (rowChoice i).1 (rowChoice i).2 i
    dsimp only [bundleValue] at hi ⊢
    change bundleSum (J0 i) (bundle A i) ≤ q * choresMMS J0 i
    rw [hJ0_mms i]
    exact hi

theorem threshold_lemma_chores {n m : ℕ} [NeZero n] {R : Ranking n m}
    (hR : Realizable R) (q : ℝ) :
    (∃ A : Allocation n m, ∀ v ∈ CompatClass R, choresAcceptable v q A) ↔
      (∀ v ∈ CompatClass R, ∃ A : Allocation n m, choresAcceptable v q A) := by
  constructor
  · rintro ⟨A, hA⟩ v hv
    exact ⟨A, hA v hv⟩
  · intro h
    obtain ⟨J0, hJ0_mem, _, hJ0_iff⟩ := row_mixing_chores (CompatClass R) Set.Subset.rfl hR q
    obtain ⟨A, hA⟩ := h J0 hJ0_mem
    exact ⟨A, (hJ0_iff A).mp hA⟩

theorem row_mixing_goods {n m : ℕ} [NeZero n] {R : Ranking n m}
    (F : Set (Valuation n m)) (hF_sub : F ⊆ CompatClass R) (hF_ne : F.Nonempty)
    {q : ℝ} (hq : 0 ≤ q) :
    ∃ J0 ∈ CompatClass R, (∀ i, ∃ v ∈ F, J0 i = v i) ∧
      ∀ A : Allocation n m, goodsAcceptable J0 q A ↔ ∀ v ∈ F, goodsAcceptable v q A := by
  classical
  have htot : ∀ i (X Y : Finset (Fin m)), R i Y X ∨ R i X Y := by
    intro i X Y
    obtain ⟨v0, hv0⟩ := hF_ne
    have hvR := (hF_sub hv0).2
    rw [← hvR]
    exact le_total (bundleSum (v0 i) Y) (bundleSum (v0 i) X)
  have hdown : ∀ (i : Fin n) (v : F) (X Y : Finset (Fin m)),
      R i Y X → goodsMMS v.1 i ≤ q * bundleSum (v.1 i) Y →
      goodsMMS v.1 i ≤ q * bundleSum (v.1 i) X := by
    intro i v X Y hYX hY
    have hvR := (hF_sub v.2).2
    rw [← hvR] at hYX
    exact hY.trans (mul_le_mul_of_nonneg_left hYX hq)
  have hseg : ∀ i : Fin n, ∃ v0 : F, ∀ v : F,
      (Finset.univ.filter fun S => goodsMMS v0.1 i ≤ q * bundleSum (v0.1 i) S) ⊆
      (Finset.univ.filter fun S => goodsMMS v.1 i ≤ q * bundleSum (v.1 i) S) := by
    intro i
    obtain ⟨v_any, hv_any⟩ := hF_ne
    exact exists_min_segment (fun X Y => R i Y X) (htot i) ⟨⟨v_any, hv_any⟩⟩
      (fun v : F => Finset.univ.filter fun S => goodsMMS v.1 i ≤ q * bundleSum (v.1 i) S)
      (fun v X Y hYX hY => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hdown i v X Y hYX (Finset.mem_filter.mp hY).2⟩)
  choose rowChoice hrowChoice using hseg
  let J0 : Valuation n m := mixRows fun i => (rowChoice i).1
  have hJ0_compat : J0 ∈ CompatClass R :=
    mixRows_mem_compat (fun i => (rowChoice i).1) fun i => hF_sub (rowChoice i).2
  have hJ0_mms : ∀ i, goodsMMS J0 i = goodsMMS (rowChoice i).1 i := by
    intro i
    simp only [goodsMMS, bundleValue, J0, mixRows]
  refine ⟨J0, hJ0_compat, fun i => ⟨(rowChoice i).1, (rowChoice i).2, rfl⟩, fun A => ?_⟩
  constructor
  · intro hA v hv i
    have hsub := hrowChoice i ⟨v, hv⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ (bundle A i), ?_⟩)
    · exact (Finset.mem_filter.mp hsub).2
    · have hi := hA i
      dsimp only [bundleValue, J0, mixRows] at hi
      rw [← hJ0_mms i]
      exact hi
  · intro hA i
    have hi := hA (rowChoice i).1 (rowChoice i).2 i
    dsimp only [bundleValue] at hi ⊢
    change goodsMMS J0 i ≤ q * bundleSum (J0 i) (bundle A i)
    rw [hJ0_mms i]
    exact hi

theorem threshold_lemma_goods {n m : ℕ} [NeZero n] {R : Ranking n m}
    (hR : Realizable R) {q : ℝ} (hq : 0 ≤ q) :
    (∃ A : Allocation n m, ∀ v ∈ CompatClass R, goodsAcceptable v q A) ↔
      (∀ v ∈ CompatClass R, ∃ A : Allocation n m, goodsAcceptable v q A) := by
  constructor
  · rintro ⟨A, hA⟩ v hv
    exact ⟨A, hA v hv⟩
  · intro h
    obtain ⟨J0, hJ0_mem, _, hJ0_iff⟩ := row_mixing_goods (CompatClass R) Set.Subset.rfl hR hq
    obtain ⟨A, hA⟩ := h J0 hJ0_mem
    exact ⟨A, (hJ0_iff A).mp hA⟩

theorem row_mixing_cardinal_consequence_chores {n m : ℕ} [NeZero n] {R : Ranking n m}
    (F : Set (Valuation n m)) (hF_sub : F ⊆ CompatClass R) (hF_ne : F.Nonempty)
    {q : ℝ} (hq : 1 ≤ q)
    (hlb : ∀ A : Allocation n m, ∃ v ∈ F, q * choresAlphaOpt v < choresLoss A v) :
    ∃ J0 ∈ CompatClass R, q < choresAlphaOpt J0 := by
  obtain ⟨J0, hJ0_mem, _, hJ0_iff⟩ := row_mixing_chores F hF_sub hF_ne q
  refine ⟨J0, hJ0_mem, ?_⟩
  obtain ⟨A0, hA0⟩ := exists_choresAlphaOpt J0
  rw [← hA0]
  by_contra hle
  push Not at hle
  have hacc : choresAcceptable J0 q A0 :=
    (choresLoss_le_iff (hJ0_mem.1) hq A0).mp hle
  have hall : ∀ v ∈ F, choresAcceptable v q A0 := (hJ0_iff A0).mp hacc
  obtain ⟨v, hv, hv_gt⟩ := hlb A0
  have hv_le : choresLoss A0 v ≤ q := (choresLoss_le_iff (hF_sub hv).1 hq A0).mpr (hall v hv)
  have hv_opt : q ≤ q * choresAlphaOpt v := by
    calc q = q * 1 := (mul_one q).symm
      _ ≤ q * choresAlphaOpt v := mul_le_mul_of_nonneg_left (one_le_choresAlphaOpt v) (zero_le_one.trans hq)
  linarith

end CompMMS

/-! ## Section 2: Two Agents Have Exact Distortion 1 for All Item Counts -/

namespace CompMMS.TwoAgents

open CompMMS

private def twoPartition {m : ℕ} (S : Finset (Fin m)) : Allocation 2 m :=
  fun e => if e ∈ S then 0 else 1

private theorem bundle_twoPartition_zero {m : ℕ} (S : Finset (Fin m)) :
    bundle (twoPartition S) 0 = S := by
  ext e
  simp [bundle, twoPartition]

private theorem bundle_twoPartition_one {m : ℕ} (S : Finset (Fin m)) :
    bundle (twoPartition S) 1 = Sᶜ := by
  ext e
  simp [bundle, twoPartition]

private theorem twoPartition_sum_eq {m : ℕ} (c : Fin m → ℝ) (S : Finset (Fin m)) :
    bundleSum c S + bundleSum c Sᶜ = ∑ e : Fin m, c e := by
  have h := sum_bundles c (twoPartition S)
  rw [Fin.sum_univ_two] at h
  dsimp only [bundleValue, bundleSum] at h ⊢
  simpa [bundle_twoPartition_zero, bundle_twoPartition_one] using h

private theorem two_agent_half_chores {m : ℕ} (v : Valuation 2 m) :
    (∑ e : Fin m, v 1 e) / 2 ≤ choresMMS v 1 := by
  obtain ⟨P, hP⟩ := exists_choresMMS_partition v 1
  have hsum : bundleValue v 1 P 0 + bundleValue v 1 P 1 = ∑ e : Fin m, v 1 e := by
    have h := sum_bundles (v 1) P
    rw [Fin.sum_univ_two] at h
    exact h
  have h0 : bundleValue v 1 P 0 ≤ choresMMS v 1 := by
    rw [← hP]
    exact le_ciSup (f := fun j : Fin 2 => bundleValue v 1 P j) (Finite.bddAbove_range _) 0
  have h1 : bundleValue v 1 P 1 ≤ choresMMS v 1 := by
    rw [← hP]
    exact le_ciSup (f := fun j : Fin 2 => bundleValue v 1 P j) (Finite.bddAbove_range _) 1
  linarith

private theorem two_agent_half_goods {m : ℕ} (v : Valuation 2 m) :
    goodsMMS v 1 ≤ (∑ e : Fin m, v 1 e) / 2 := by
  obtain ⟨P, hP⟩ := exists_goodsMMS_partition v 1
  have hsum : bundleValue v 1 P 0 + bundleValue v 1 P 1 = ∑ e : Fin m, v 1 e := by
    have h := sum_bundles (v 1) P
    rw [Fin.sum_univ_two] at h
    exact h
  have h0 : goodsMMS v 1 ≤ bundleValue v 1 P 0 := by
    rw [← hP]
    exact ciInf_le (Finite.bddBelow_range _) 0
  have h1 : goodsMMS v 1 ≤ bundleValue v 1 P 1 := by
    rw [← hP]
    exact ciInf_le (Finite.bddBelow_range _) 1
  linarith

private noncomputable def cutChores (m : ℕ) : Rule 2 m := by
  classical
  exact fun R =>
    if h : ∃ S : Finset (Fin m), ∀ T : Finset (Fin m),
        R 0 (if R 0 S Sᶜ then Sᶜ else S) (if R 0 T Tᶜ then Tᶜ else T) then
      let S0 := Classical.choose h
      if R 1 S0 S0ᶜ then fun e => if e ∈ S0 then 1 else 0
      else twoPartition S0
    else fun _ => 0

private noncomputable def cutGoods (m : ℕ) : Rule 2 m := by
  classical
  exact fun R =>
    if h : ∃ S : Finset (Fin m), ∀ T : Finset (Fin m),
        R 0 (if R 0 T Tᶜ then T else Tᶜ) (if R 0 S Sᶜ then S else Sᶜ) then
      let S0 := Classical.choose h
      if R 1 S0 S0ᶜ then twoPartition S0
      else fun e => if e ∈ S0 then 1 else 0
    else fun _ => 0

theorem two_agent_chores_distortion_one (m : ℕ) :
    ∀ v : Valuation 2 m, Nonneg v →
      choresLoss (cutChores m (inducesRanking v)) v = 1 ∧ choresAlphaOpt v = 1 := by
  classical
  intro v hv
  have hex : ∃ S : Finset (Fin m), ∀ T : Finset (Fin m),
      inducesRanking v 0 (if inducesRanking v 0 S Sᶜ then Sᶜ else S)
        (if inducesRanking v 0 T Tᶜ then Tᶜ else T) := by
    let f : Finset (Fin m) → ℝ := fun T => max (bundleSum (v 0) T) (bundleSum (v 0) Tᶜ)
    obtain ⟨S0, _, hS0⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
    refine ⟨S0, fun T => ?_⟩
    change bundleSum (v 0) (if bundleSum (v 0) S0 ≤ bundleSum (v 0) S0ᶜ then S0ᶜ else S0) ≤
      bundleSum (v 0) (if bundleSum (v 0) T ≤ bundleSum (v 0) Tᶜ then Tᶜ else T)
    have hmax (X : Finset (Fin m)) :
        bundleSum (v 0) (if bundleSum (v 0) X ≤ bundleSum (v 0) Xᶜ then Xᶜ else X) = f X := by
      split_ifs with hle
      · exact (max_eq_right hle).symm
      · exact (max_eq_left (le_of_not_ge hle)).symm
    rw [hmax S0, hmax T]
    exact hS0 T (Finset.mem_univ T)
  let A := cutChores m (inducesRanking v)
  have hA_def : A = if inducesRanking v 1 (Classical.choose hex) (Classical.choose hex)ᶜ
      then (fun e => if e ∈ Classical.choose hex then 1 else 0)
      else twoPartition (Classical.choose hex) := by
    simp only [A, cutChores, hex, ↓reduceDIte]
  let S0 := Classical.choose hex
  have hS0_spec := Classical.choose_spec hex
  have h0_mms : bundleSum (v 0) S0 ≤ choresMMS v 0 ∧ bundleSum (v 0) S0ᶜ ≤ choresMMS v 0 := by
    obtain ⟨P, hP⟩ := exists_choresMMS_partition v 0
    let T := bundle P 0
    have hT_c : Tᶜ = bundle P 1 := by
      ext e
      simp only [T, bundle, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
      have hPe : (P e).val = 0 ∨ (P e).val = 1 := by omega
      rcases hPe with hPe | hPe <;> simp [Fin.ext_iff, hPe]
    have hT_bound : max (bundleSum (v 0) T) (bundleSum (v 0) Tᶜ) ≤ choresMMS v 0 := by
      rw [← hP, max_le_iff]
      constructor
      · exact le_ciSup (f := fun j : Fin 2 => bundleValue v 0 P j) (Finite.bddAbove_range _) 0
      · rw [hT_c]
        exact le_ciSup (f := fun j : Fin 2 => bundleValue v 0 P j) (Finite.bddAbove_range _) 1
    have hS0_le := hS0_spec T
    change bundleSum (v 0) (if bundleSum (v 0) S0 ≤ bundleSum (v 0) S0ᶜ then S0ᶜ else S0) ≤
      bundleSum (v 0) (if bundleSum (v 0) T ≤ bundleSum (v 0) Tᶜ then Tᶜ else T) at hS0_le
    have hmax (X : Finset (Fin m)) :
        bundleSum (v 0) (if bundleSum (v 0) X ≤ bundleSum (v 0) Xᶜ then Xᶜ else X) =
          max (bundleSum (v 0) X) (bundleSum (v 0) Xᶜ) := by
      split_ifs with hle <;> [exact (max_eq_right hle).symm; exact (max_eq_left (le_of_not_ge hle)).symm]
    rw [hmax S0, hmax T] at hS0_le
    exact max_le_iff.mp (hS0_le.trans hT_bound)
  have hacc : choresAcceptable v 1 A := by
    intro i
    rw [one_mul]
    fin_cases i
    · rw [hA_def]
      split_ifs with h1
      · have hb : bundle (fun e => if e ∈ S0 then (1 : Fin 2) else 0) 0 = S0ᶜ := by
          ext e; simp [bundle]
        change bundleSum (v 0) (bundle _ 0) ≤ choresMMS v 0
        rw [hb]
        exact h0_mms.2
      · change bundleSum (v 0) (bundle (twoPartition S0) 0) ≤ choresMMS v 0
        rw [bundle_twoPartition_zero]
        exact h0_mms.1
    · rw [hA_def]
      have hhalf := two_agent_half_chores v
      have hsum := twoPartition_sum_eq (v 1) S0
      split_ifs with h1
      · have hb : bundle (fun e => if e ∈ S0 then (1 : Fin 2) else 0) 1 = S0 := by
          ext e; simp [bundle]
        change bundleSum (v 1) (bundle _ 1) ≤ choresMMS v 1
        rw [hb]
        have hle : bundleSum (v 1) S0 ≤ bundleSum (v 1) S0ᶜ := h1
        linarith
      · change bundleSum (v 1) (bundle (twoPartition S0) 1) ≤ choresMMS v 1
        rw [bundle_twoPartition_one]
        have hlt : bundleSum (v 1) S0ᶜ < bundleSum (v 1) S0 := lt_of_not_ge h1
        linarith
  have hloss : choresLoss A v ≤ 1 := (choresLoss_le_iff hv le_rfl A).mpr hacc
  have hloss_eq : choresLoss A v = 1 := le_antisymm hloss (one_le_choresLoss A v)
  have hopt_eq : choresAlphaOpt v = 1 :=
    le_antisymm ((ciInf_le (Finite.bddBelow_range _) A).trans hloss) (one_le_choresAlphaOpt v)
  exact ⟨hloss_eq, hopt_eq⟩

theorem two_agent_goods_distortion_one (m : ℕ) :
    ∀ v : Valuation 2 m, Nonneg v →
      goodsLoss (cutGoods m (inducesRanking v)) v = 1 ∧ goodsAlphaOpt v = 1 := by
  classical
  intro v hv
  have hex : ∃ S : Finset (Fin m), ∀ T : Finset (Fin m),
      inducesRanking v 0 (if inducesRanking v 0 T Tᶜ then T else Tᶜ)
        (if inducesRanking v 0 S Sᶜ then S else Sᶜ) := by
    let f : Finset (Fin m) → ℝ := fun T => min (bundleSum (v 0) T) (bundleSum (v 0) Tᶜ)
    obtain ⟨S0, _, hS0⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
    refine ⟨S0, fun T => ?_⟩
    change bundleSum (v 0) (if bundleSum (v 0) T ≤ bundleSum (v 0) Tᶜ then T else Tᶜ) ≤
      bundleSum (v 0) (if bundleSum (v 0) S0 ≤ bundleSum (v 0) S0ᶜ then S0 else S0ᶜ)
    have hmin (X : Finset (Fin m)) :
        bundleSum (v 0) (if bundleSum (v 0) X ≤ bundleSum (v 0) Xᶜ then X else Xᶜ) = f X := by
      split_ifs with hle
      · exact (min_eq_left hle).symm
      · exact (min_eq_right (le_of_not_ge hle)).symm
    rw [hmin S0, hmin T]
    exact hS0 T (Finset.mem_univ T)
  let A := cutGoods m (inducesRanking v)
  have hA_def : A = if inducesRanking v 1 (Classical.choose hex) (Classical.choose hex)ᶜ
      then twoPartition (Classical.choose hex)
      else (fun e => if e ∈ Classical.choose hex then 1 else 0) := by
    simp only [A, cutGoods, hex, ↓reduceDIte]
  let S0 := Classical.choose hex
  have hS0_spec := Classical.choose_spec hex
  have h0_mms : goodsMMS v 0 ≤ bundleSum (v 0) S0 ∧ goodsMMS v 0 ≤ bundleSum (v 0) S0ᶜ := by
    obtain ⟨P, hP⟩ := exists_goodsMMS_partition v 0
    let T := bundle P 0
    have hT_c : Tᶜ = bundle P 1 := by
      ext e
      simp only [T, bundle, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
      have hPe : (P e).val = 0 ∨ (P e).val = 1 := by omega
      rcases hPe with hPe | hPe <;> simp [Fin.ext_iff, hPe]
    have hT_bound : goodsMMS v 0 ≤ min (bundleSum (v 0) T) (bundleSum (v 0) Tᶜ) := by
      rw [← hP, le_min_iff]
      constructor
      · exact ciInf_le (Finite.bddBelow_range _) 0
      · rw [hT_c]
        exact ciInf_le (Finite.bddBelow_range _) 1
    have hS0_le := hS0_spec T
    change bundleSum (v 0) (if bundleSum (v 0) T ≤ bundleSum (v 0) Tᶜ then T else Tᶜ) ≤
      bundleSum (v 0) (if bundleSum (v 0) S0 ≤ bundleSum (v 0) S0ᶜ then S0 else S0ᶜ) at hS0_le
    have hmin (X : Finset (Fin m)) :
        bundleSum (v 0) (if bundleSum (v 0) X ≤ bundleSum (v 0) Xᶜ then X else Xᶜ) =
          min (bundleSum (v 0) X) (bundleSum (v 0) Xᶜ) := by
      split_ifs with hle <;> [exact (min_eq_left hle).symm; exact (min_eq_right (le_of_not_ge hle)).symm]
    rw [hmin S0, hmin T] at hS0_le
    exact le_min_iff.mp (hT_bound.trans hS0_le)
  have hacc : goodsAcceptable v 1 A := by
    intro i
    rw [one_mul]
    fin_cases i
    · rw [hA_def]
      split_ifs with h1
      · change goodsMMS v 0 ≤ bundleSum (v 0) (bundle (twoPartition S0) 0)
        rw [bundle_twoPartition_zero]
        exact h0_mms.1
      · have hb : bundle (fun e => if e ∈ S0 then (1 : Fin 2) else 0) 0 = S0ᶜ := by
          ext e; simp [bundle]
        change goodsMMS v 0 ≤ bundleSum (v 0) (bundle _ 0)
        rw [hb]
        exact h0_mms.2
    · rw [hA_def]
      have hhalf := two_agent_half_goods v
      have hsum := twoPartition_sum_eq (v 1) S0
      split_ifs with h1
      · change goodsMMS v 1 ≤ bundleSum (v 1) (bundle (twoPartition S0) 1)
        rw [bundle_twoPartition_one]
        have hle : bundleSum (v 1) S0 ≤ bundleSum (v 1) S0ᶜ := h1
        linarith
      · have hb : bundle (fun e => if e ∈ S0 then (1 : Fin 2) else 0) 1 = S0 := by
          ext e; simp [bundle]
        change goodsMMS v 1 ≤ bundleSum (v 1) (bundle _ 1)
        rw [hb]
        have hlt : bundleSum (v 1) S0ᶜ < bundleSum (v 1) S0 := lt_of_not_ge h1
        linarith
  have hloss : goodsLoss A v ≤ (1 : ℝ) := (goodsLoss_le_iff hv le_rfl A).mpr hacc
  have hloss_eq : goodsLoss A v = 1 := le_antisymm hloss (one_le_goodsLoss A v)
  have hopt_eq : goodsAlphaOpt v = 1 :=
    le_antisymm ((Finset.inf'_le _ (Finset.mem_univ A)).trans hloss) (one_le_goodsAlphaOpt v)
  exact ⟨hloss_eq, hopt_eq⟩

end CompMMS.TwoAgents

/-! ## Section 3: Strict Common Refinements and Lower-Bound Certificates -/

namespace CompMMS.LowerCerts

open CompMMS

def toReal {n m : ℕ} (J : Fin n → Fin m → ℕ) : Valuation n m :=
  fun i e => (J i e : ℝ)

theorem toReal_nonneg {n m : ℕ} (J : Fin n → Fin m → ℕ) : Nonneg (toReal J) :=
  fun _ _ => Nat.cast_nonneg _

def bundleSumNat {m : ℕ} (c : Fin m → ℕ) (S : Finset (Fin m)) : ℕ :=
  ∑ e ∈ S, c e

theorem bundleSum_toReal {m : ℕ} (c : Fin m → ℕ) (S : Finset (Fin m)) :
    bundleSum (fun e => (c e : ℝ)) S = (bundleSumNat c S : ℝ) := by
  simp [bundleSum, bundleSumNat]

def binWeight {m : ℕ} (S : Finset (Fin m)) : ℕ :=
  ∑ e ∈ S, 2 ^ e.val

private theorem sum_pow_two_lt : ∀ k : ℕ, ∀ S : Finset ℕ,
    (∀ x ∈ S, x < k) → (∑ x ∈ S, 2 ^ x) < 2 ^ k
  | 0, S, hS => by
    have h0 : S = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      exact absurd (hS x hx) (Nat.not_lt_zero x)
    subst h0
    simp
  | k + 1, S, hS => by
    by_cases hk : k ∈ S
    · have hsub : ∀ x ∈ S.erase k, x < k := by
        intro x hx
        have hxS := (Finset.mem_erase.mp hx).2
        have hxne := (Finset.mem_erase.mp hx).1
        have := hS x hxS
        omega
      have ih := sum_pow_two_lt k (S.erase k) hsub
      have hsplit : ∑ x ∈ S, 2 ^ x = 2 ^ k + ∑ x ∈ S.erase k, 2 ^ x := by
        rw [← Finset.add_sum_erase S (fun x => 2 ^ x) hk]
      rw [hsplit, Nat.pow_succ, mul_two]
      omega
    · have hsub : ∀ x ∈ S, x < k := by
        intro x hx
        have := hS x hx
        have hne : x ≠ k := fun h => hk (h ▸ hx)
        omega
      have ih := sum_pow_two_lt k S hsub
      calc
        ∑ x ∈ S, 2 ^ x < 2 ^ k := ih
        _ ≤ 2 ^ k + 2 ^ k := Nat.le_add_right _ _
        _ = 2 ^ (k + 1) := by rw [Nat.pow_succ, mul_two]

theorem binWeight_lt {m : ℕ} (S : Finset (Fin m)) : binWeight S < 2 ^ m := by
  unfold binWeight
  have hmap : ∑ e ∈ S, 2 ^ e.val = ∑ x ∈ S.image Fin.val, 2 ^ x := by
    rw [Finset.sum_image]
    intro a _ b _ h
    exact Fin.ext h
  rw [hmap]
  refine sum_pow_two_lt m (S.image Fin.val) ?_
  intro x hx
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
  exact e.isLt

private theorem pow_two_sum_inj : ∀ k : ℕ, ∀ S T : Finset ℕ,
    (∀ x ∈ S, x < k) → (∀ x ∈ T, x < k) →
    (∑ x ∈ S, 2 ^ x) = (∑ x ∈ T, 2 ^ x) → S = T
  | 0, S, T, hS, hT, _ => by
    have hS0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      Nat.not_lt_zero x (hS x hx)
    have hT0 : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      Nat.not_lt_zero x (hT x hx)
    rw [hS0, hT0]
  | k + 1, S, T, hS, hT, heq => by
    by_cases hkS : k ∈ S <;> by_cases hkT : k ∈ T
    · have hS' : ∀ x ∈ S.erase k, x < k := fun x hx =>
        by have := hS x (Finset.mem_of_mem_erase hx); have := (Finset.mem_erase.mp hx).1; omega
      have hT' : ∀ x ∈ T.erase k, x < k := fun x hx =>
        by have := hT x (Finset.mem_of_mem_erase hx); have := (Finset.mem_erase.mp hx).1; omega
      have heq' : ∑ x ∈ S.erase k, 2 ^ x = ∑ x ∈ T.erase k, 2 ^ x := by
        have h1 := Finset.add_sum_erase S (fun x => 2 ^ x) hkS
        have h2 := Finset.add_sum_erase T (fun x => 2 ^ x) hkT
        omega
      have ih := pow_two_sum_inj k (S.erase k) (T.erase k) hS' hT' heq'
      rw [← Finset.insert_erase hkS, ← Finset.insert_erase hkT, ih]
    · have hT' : ∀ x ∈ T, x < k := fun x hx =>
        by have := hT x hx; have hne : x ≠ k := fun h => hkT (h ▸ hx); omega
      have hlt := sum_pow_two_lt k T hT'
      have hge : 2 ^ k ≤ ∑ x ∈ S, 2 ^ x :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hkS
      omega
    · have hS' : ∀ x ∈ S, x < k := fun x hx =>
        by have := hS x hx; have hne : x ≠ k := fun h => hkS (h ▸ hx); omega
      have hlt := sum_pow_two_lt k S hS'
      have hge : 2 ^ k ≤ ∑ x ∈ T, 2 ^ x :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hkT
      omega
    · have hS' : ∀ x ∈ S, x < k := fun x hx =>
        by have := hS x hx; have hne : x ≠ k := fun h => hkS (h ▸ hx); omega
      have hT' : ∀ x ∈ T, x < k := fun x hx =>
        by have := hT x hx; have hne : x ≠ k := fun h => hkT (h ▸ hx); omega
      exact pow_two_sum_inj k S T hS' hT' heq

theorem binWeight_inj {m : ℕ} {S T : Finset (Fin m)}
    (h : binWeight S = binWeight T) : S = T := by
  unfold binWeight at h
  have hmap (U : Finset (Fin m)) :
      ∑ e ∈ U, 2 ^ e.val = ∑ x ∈ U.image Fin.val, 2 ^ x := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact Fin.ext hab
  rw [hmap S, hmap T] at h
  have himg := pow_two_sum_inj m (S.image Fin.val) (T.image Fin.val)
    (fun x hx => by obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx; exact e.isLt)
    (fun x hx => by obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx; exact e.isLt) h
  ext e
  constructor <;> intro he
  · have : e.val ∈ T.image Fin.val := himg ▸ Finset.mem_image_of_mem Fin.val he
    obtain ⟨e', he', hval⟩ := Finset.mem_image.mp this
    exact (Fin.ext hval.symm) ▸ he'
  · have : e.val ∈ S.image Fin.val := himg.symm ▸ Finset.mem_image_of_mem Fin.val he
    obtain ⟨e', he', hval⟩ := Finset.mem_image.mp this
    exact (Fin.ext hval.symm) ▸ he'

def refinedP {n m : ℕ} (J1 J2 : Fin n → Fin m → ℕ) : Fin n → Fin m → ℕ :=
  fun i e => 2 ^ m * (J1 i e + J2 i e) + 2 ^ e.val

def refinedF {n m : ℕ} (J P : Fin n → Fin m → ℕ) (K : ℕ) : Fin n → Fin m → ℕ :=
  fun i e => K * J i e + P i e

def SingleUnitDiff {n m : ℕ} (J1 J2 : Fin n → Fin m → ℕ) : Prop :=
  ∀ i, ∃ e0, (∀ e ≠ e0, J1 i e = J2 i e) ∧
    Int.natAbs ((J1 i e0 : ℤ) - (J2 i e0 : ℤ)) ≤ 1

private theorem diff_pair_bounds {m : ℕ} {r1 r2 : Fin m → ℕ}
    (hdiff : ∃ e0, (∀ e ≠ e0, r1 e = r2 e) ∧ Int.natAbs ((r1 e0 : ℤ) - (r2 e0 : ℤ)) ≤ 1)
    (S T : Finset (Fin m)) :
    Int.natAbs (((bundleSumNat r1 S : ℤ) - bundleSumNat r1 T) -
      ((bundleSumNat r2 S : ℤ) - bundleSumNat r2 T)) ≤ 1 := by
  obtain ⟨e0, heq, h1⟩ := hdiff
  have hsum_diff (U : Finset (Fin m)) :
      (bundleSumNat r1 U : ℤ) - bundleSumNat r2 U =
        if e0 ∈ U then (r1 e0 : ℤ) - r2 e0 else 0 := by
    unfold bundleSumNat
    push_cast
    rw [← Finset.sum_sub_distrib]
    have hzero : ∀ e ∈ U, e ≠ e0 → (r1 e : ℤ) - r2 e = 0 := fun e _ hne => by
      rw [heq e hne, sub_self]
    split_ifs with hmem
    · rw [Finset.sum_eq_single e0 (fun e he hne => hzero e he hne) (fun h => absurd hmem h)]
    · exact Finset.sum_eq_zero fun e he => hzero e he (fun h => hmem (h ▸ he))
  have hS := hsum_diff S
  have hT := hsum_diff T
  have heq_rearr :
      ((bundleSumNat r1 S : ℤ) - bundleSumNat r1 T) -
        ((bundleSumNat r2 S : ℤ) - bundleSumNat r2 T) =
      ((bundleSumNat r1 S : ℤ) - bundleSumNat r2 S) -
        ((bundleSumNat r1 T : ℤ) - bundleSumNat r2 T) := by ring
  rw [heq_rearr, hS, hT]
  split_ifs <;> omega

theorem refinement_sameRanking {n m : ℕ} (J1 J2 : Fin n → Fin m → ℕ)
    (hdiff : SingleUnitDiff J1 J2) (K : ℕ) :
    SameRanking (toReal (refinedF J1 (refinedP J1 J2) K)) (toReal (refinedP J1 J2)) ∧
    SameRanking (toReal (refinedF J2 (refinedP J1 J2) K)) (toReal (refinedP J1 J2)) := by
  let P := refinedP J1 J2
  have hP_sum (i : Fin n) (S : Finset (Fin m)) :
      bundleSumNat (P i) S = 2 ^ m * (bundleSumNat (J1 i) S + bundleSumNat (J2 i) S) + binWeight S := by
    simp only [P, refinedP, bundleSumNat, binWeight, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hF_sum (J : Fin n → Fin m → ℕ) (i : Fin n) (S : Finset (Fin m)) :
      bundleSumNat (refinedF J P K i) S = K * bundleSumNat (J i) S + bundleSumNat (P i) S := by
    simp only [refinedF, bundleSumNat, Finset.sum_add_distrib, ← Finset.mul_sum]
  have one_side : ∀ (J : Fin n → Fin m → ℕ), (J = J1 ∨ J = J2) →
      SameRanking (toReal (refinedF J P K)) (toReal P) := by
    intro J hJ
    rw [sameRanking_iff]
    intro i S T
    unfold toReal
    rw [bundleSum_toReal, bundleSum_toReal, bundleSum_toReal, bundleSum_toReal]
    norm_cast
    rw [hF_sum J i S, hF_sum J i T]
    have hP_S := hP_sum i S
    have hP_T := hP_sum i T
    have hbS := binWeight_lt S
    have hbT := binWeight_lt T
    have hd := diff_pair_bounds (hdiff i) S T
    set s1 := bundleSumNat (J1 i) S
    set t1 := bundleSumNat (J1 i) T
    set s2 := bundleSumNat (J2 i) S
    set t2 := bundleSumNat (J2 i) T
    set sj := bundleSumNat (J i) S
    set tj := bundleSumNat (J i) T
    have hJ_cases : (sj = s1 ∧ tj = t1) ∨ (sj = s2 ∧ tj = t2) := by
      rcases hJ with rfl | rfl <;> simp [sj, tj, s1, t1, s2, t2]
    have hsplit : ((s1 + s2 : ℤ) < t1 + t2) ∨ (s1 + s2 = t1 + t2) ∨ ((t1 + t2 : ℤ) < s1 + s2) := by
      omega
    rcases hsplit with hlt | heq | hgt
    · -- s1 + s2 < t1 + t2 implies s1 <= t1 and s2 <= t2, and P(S) < P(T)
      have hle1 : s1 ≤ t1 := by omega
      have hle2 : s2 ≤ t2 := by omega
      have hleJ : sj ≤ tj := by rcases hJ_cases with ⟨hsj, htj⟩ | ⟨hsj, htj⟩ <;> rw [hsj, htj] <;> assumption
      have hP_lt : bundleSumNat (P i) S < bundleSumNat (P i) T := by
        rw [hP_S, hP_T]
        have hmul : 2 ^ m * (s1 + s2) + 2 ^ m ≤ 2 ^ m * (t1 + t2) := by
          have : s1 + s2 + 1 ≤ t1 + t2 := by omega
          calc 2 ^ m * (s1 + s2) + 2 ^ m = 2 ^ m * (s1 + s2 + 1) := by ring
            _ ≤ 2 ^ m * (t1 + t2) := Nat.mul_le_mul_left _ this
        omega
      have hF_lt : K * sj + bundleSumNat (P i) S ≤ K * tj + bundleSumNat (P i) T := by
        have hK : K * sj ≤ K * tj := Nat.mul_le_mul_left K hleJ
        omega
      exact ⟨fun _ => hP_lt.le, fun _ => hF_lt⟩
    · -- s1 + s2 = t1 + t2 implies s1 = t1 and s2 = t2!
      have heq1 : s1 = t1 := by omega
      have heq2 : s2 = t2 := by omega
      have heqJ : sj = tj := by rcases hJ_cases with ⟨hsj, htj⟩ | ⟨hsj, htj⟩ <;> rw [hsj, htj] <;> omega
      rw [heqJ]
      constructor <;> intro h <;> omega
    · -- t1 + t2 < s1 + s2 implies t1 <= s1 and t2 <= s2, and P(T) < P(S)
      have hle1 : t1 ≤ s1 := by omega
      have hle2 : t2 ≤ s2 := by omega
      have hleJ : tj ≤ sj := by rcases hJ_cases with ⟨hsj, htj⟩ | ⟨hsj, htj⟩ <;> rw [hsj, htj] <;> assumption
      have hP_gt : bundleSumNat (P i) T < bundleSumNat (P i) S := by
        rw [hP_S, hP_T]
        have hmul : 2 ^ m * (t1 + t2) + 2 ^ m ≤ 2 ^ m * (s1 + s2) := by
          have : t1 + t2 + 1 ≤ s1 + s2 := by omega
          calc 2 ^ m * (t1 + t2) + 2 ^ m = 2 ^ m * (t1 + t2 + 1) := by ring
            _ ≤ 2 ^ m * (s1 + s2) := Nat.mul_le_mul_left _ this
        omega
      have hF_gt : K * tj + bundleSumNat (P i) T < K * sj + bundleSumNat (P i) S := by
        have hK : K * tj ≤ K * sj := Nat.mul_le_mul_left K hleJ
        omega
      constructor <;> intro h <;> omega
  exact ⟨one_side J1 (Or.inl rfl), one_side J2 (Or.inr rfl)⟩

theorem refinement_strict_order {n m : ℕ} (J1 J2 : Fin n → Fin m → ℕ)
    (i : Fin n) {S T : Finset (Fin m)} (hne : S ≠ T) :
    bundleSum (toReal (refinedP J1 J2) i) S ≠ bundleSum (toReal (refinedP J1 J2) i) T := by
  unfold toReal
  rw [bundleSum_toReal, bundleSum_toReal]
  norm_cast
  intro heq
  have hsum (U : Finset (Fin m)) :
      bundleSumNat (refinedP J1 J2 i) U =
        2 ^ m * (bundleSumNat (J1 i) U + bundleSumNat (J2 i) U) + binWeight U := by
    simp only [refinedP, bundleSumNat, binWeight, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum S, hsum T] at heq
  have hbS := binWeight_lt S
  have hbT := binWeight_lt T
  have hmod : binWeight S = binWeight T := by
    have h1 := congrArg (· % 2 ^ m) heq
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hbS, Nat.mod_eq_of_lt hbT] at h1
    exact h1
  exact hne (binWeight_inj hmod)

theorem limit_lower_bound_chores {n m : ℕ} [NeZero n]
    (J1 J2 : Fin n → Fin m → ℕ) (hdiff : SingleUnitDiff J1 J2)
    (L : ℝ) (hL : 1 ≤ L)
    (hpos1 : ∀ i, 0 < choresMMS (toReal J1) i)
    (hpos2 : ∀ i, 0 < choresMMS (toReal J2) i)
    (hwit1 : ∃ W1 : Allocation n m, choresAcceptable (toReal J1) 1 W1)
    (hwit2 : ∃ W2 : Allocation n m, choresAcceptable (toReal J2) 1 W2)
    (hlb : ∀ A : Allocation n m,
      (∃ i, L * choresMMS (toReal J1) i ≤ bundleValue (toReal J1) i A i) ∨
      (∃ i, L * choresMMS (toReal J2) i ≤ bundleValue (toReal J2) i A i)) :
    ClassChoresDistortionAtLeast (inducesRanking (toReal (refinedP J1 J2))) L := by
  let P := refinedP J1 J2
  intro A ε hε
  let M_P : ℝ := ∑ i : Fin n, ∑ e : Fin m, (P i e : ℝ)
  have hMP_nonneg : 0 ≤ M_P := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun e _ => Nat.cast_nonneg _
  have hMP_nonneg : 0 ≤ M_P := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun e _ => Nat.cast_nonneg _
  have hP_le : ∀ i (S : Finset (Fin m)), bundleSum (toReal P i) S ≤ M_P := by
    intro i S
    calc
      bundleSum (toReal P i) S ≤ ∑ e : Fin m, (P i e : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg fun e => Nat.cast_nonneg _
      _ ≤ M_P := Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun e _ => Nat.cast_nonneg _)
        (Finset.mem_univ i)
  have hmu_min1 : ∃ i0 : Fin n, ∀ i, choresMMS (toReal J1) i0 ≤ choresMMS (toReal J1) i := by
    obtain ⟨i0, _, hi0⟩ := Finset.univ.exists_min_image (fun i => choresMMS (toReal J1) i) Finset.univ_nonempty
    exact ⟨i0, fun i => hi0 i (Finset.mem_univ i)⟩
  have hmu_min2 : ∃ i0 : Fin n, ∀ i, choresMMS (toReal J2) i0 ≤ choresMMS (toReal J2) i := by
    obtain ⟨i0, _, hi0⟩ := Finset.univ.exists_min_image (fun i => choresMMS (toReal J2) i) Finset.univ_nonempty
    exact ⟨i0, fun i => hi0 i (Finset.mem_univ i)⟩
  obtain ⟨i1, hi1⟩ := hmu_min1
  obtain ⟨i2, hi2⟩ := hmu_min2
  let mu_min : ℝ := min (choresMMS (toReal J1) i1) (choresMMS (toReal J2) i2)
  have hmu_pos : 0 < mu_min := lt_min (hpos1 i1) (hpos2 i2)
  have hmu_all : ∀ i, mu_min ≤ choresMMS (toReal J1) i ∧ mu_min ≤ choresMMS (toReal J2) i :=
    fun i => ⟨(min_le_left _ _).trans (hi1 i), (min_le_right _ _).trans (hi2 i)⟩
  let C : ℝ := M_P + 1
  have hC_pos : 0 < C := by linarith
  -- Pick K >= 1 with K > ((2 * L + 1) * C) / (ε * mu_min) + (L * C) / mu_min + 1
  obtain ⟨K, hK_real⟩ := exists_nat_gt (((2 * L + 1) * C) / (ε * mu_min) + (L * C) / mu_min + 1)
  have hK_ge1 : 1 ≤ (K : ℝ) := by
    have h1 : 0 ≤ ((2 * L + 1) * C) / (ε * mu_min) :=
      div_nonneg (mul_nonneg (by linarith) hC_pos.le) (mul_pos hε hmu_pos).le
    have h2 : 0 ≤ (L * C) / mu_min :=
      div_nonneg (mul_nonneg (by linarith) hC_pos.le) hmu_pos.le
    linarith
  have hK_pos : (0 : ℝ) < K := by linarith
  have hK_LC : L * C < (K : ℝ) * mu_min := by
    have h1 : 0 ≤ ((2 * L + 1) * C) / (ε * mu_min) :=
      div_nonneg (mul_nonneg (by linarith) hC_pos.le) (mul_pos hε hmu_pos).le
    exact (div_lt_iff₀ hmu_pos).mp (by linarith)
  have key_scale : ∀ (J : Fin n → Fin m → ℕ),
      (J = J1 ∨ J = J2) →
      (∃ W : Allocation n m, choresAcceptable (toReal J) 1 W) →
      (∀ i, mu_min ≤ choresMMS (toReal J) i) →
      (∃ i, L * choresMMS (toReal J) i ≤ bundleValue (toReal J) i A i) →
      (L - ε) * choresAlphaOpt (toReal (refinedF J P K)) <
        choresLoss A (toReal (refinedF J P K)) := by
    intro J _ ⟨W, hW⟩ hmuJ ⟨i, hi_lb⟩
    let FK := toReal (refinedF J P K)
    have hFK_sum (k : Fin n) (S : Finset (Fin m)) :
        bundleSum (FK k) S = (K : ℝ) * bundleSum (toReal J k) S + bundleSum (toReal P k) S := by
      simp only [FK, toReal, refinedF, bundleSum]
      push_cast
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    have hmms_bounds (k : Fin n) :
        (K : ℝ) * choresMMS (toReal J) k ≤ choresMMS FK k ∧
        choresMMS FK k ≤ (K : ℝ) * choresMMS (toReal J) k + M_P := by
      constructor
      · refine le_ciInf fun Q => ?_
        obtain ⟨j, hj⟩ : ∃ j, choresMMS (toReal J) k ≤ bundleValue (toReal J) k Q j := by
          by_contra! hlt
          obtain ⟨jmax, hjmax⟩ := exists_eq_ciSup_of_finite (f := fun j => bundleValue (toReal J) k Q j)
          have : (⨆ j, bundleValue (toReal J) k Q j) < choresMMS (toReal J) k := hjmax ▸ hlt jmax
          exact (not_le_of_gt this) (choresMMS_le_max (toReal J) k Q)
        have h1 : (K : ℝ) * choresMMS (toReal J) k ≤ (K : ℝ) * bundleValue (toReal J) k Q j :=
          mul_le_mul_of_nonneg_left hj hK_pos.le
        have h2 : (K : ℝ) * bundleValue (toReal J) k Q j ≤ bundleValue FK k Q j := by
          dsimp only [bundleValue]
          rw [hFK_sum]
          linarith [bundleSum_nonneg (toReal_nonneg P k) (bundle Q j)]
        exact (h1.trans h2).trans (le_ciSup (f := fun j => bundleValue FK k Q j)
          (Finite.bddAbove_range _) j)
      · obtain ⟨Q, hQ⟩ := exists_choresMMS_partition (toReal J) k
        refine (choresMMS_le_max FK k Q).trans ?_
        refine ciSup_le fun j => ?_
        dsimp only [bundleValue]
        rw [hFK_sum]
        have hQj : bundleValue (toReal J) k Q j ≤ choresMMS (toReal J) k := by
          rw [← hQ]
          exact le_ciSup (f := fun j => bundleValue (toReal J) k Q j) (Finite.bddAbove_range _) j
        dsimp only [bundleValue] at hQj
        linarith [mul_le_mul_of_nonneg_left hQj hK_pos.le, hP_le k (bundle Q j)]
    have halpha_ub : choresAlphaOpt FK ≤ 1 + C / ((K : ℝ) * mu_min) := by
      refine (ciInf_le (Finite.bddBelow_range _) W).trans ?_
      refine (choresLoss_le_iff (toReal_nonneg _) ?_ W).mpr ?_
      · have : 0 ≤ C / ((K : ℝ) * mu_min) := div_nonneg hC_pos.le (mul_pos hK_pos hmu_pos).le
        linarith
      · intro k
        have hWk := hW k
        rw [one_mul] at hWk
        dsimp only [bundleValue] at hWk ⊢
        rw [hFK_sum]
        have hlb_k := (hmms_bounds k).1
        have hmuk : mu_min ≤ choresMMS (toReal J) k := hmuJ k
        have hP_k := hP_le k (bundle W k)
        have hdiv : M_P ≤ (C / ((K : ℝ) * mu_min)) * ((K : ℝ) * choresMMS (toReal J) k) := by
          have hKm_pos : 0 < (K : ℝ) * mu_min := mul_pos hK_pos hmu_pos
          rw [div_mul_eq_mul_div, le_div_iff₀ hKm_pos]
          nlinarith [mul_le_mul_of_nonneg_left hmuk hK_pos.le]
        have hmul_k := mul_le_mul_of_nonneg_left hWk hK_pos.le
        have hC_pos_fac : 0 ≤ C / ((K : ℝ) * mu_min) :=
          div_nonneg hC_pos.le (mul_pos hK_pos hmu_pos).le
        nlinarith
    have hloss_lb : (K : ℝ) * L * choresMMS (toReal J) i /
        ((K : ℝ) * choresMMS (toReal J) i + C) ≤ choresLoss A FK := by
      have hm_pos : 0 < choresMMS FK i := by
        have := (hmms_bounds i).1
        have : 0 < (K : ℝ) * choresMMS (toReal J) i := mul_pos hK_pos (lt_of_lt_of_le hmu_pos (hmuJ i))
        linarith
      refine le_trans ?_ (le_ciSup (f := fun k => choresBundleLoss (FK k) (choresMMS FK k) (bundle A k))
        (Finite.bddAbove_range _) i)
      unfold choresBundleLoss
      simp only [not_le_of_gt hm_pos, ↓reduceIte]
      refine le_trans ?_ (le_max_right _ _)
      have hnum : (K : ℝ) * L * choresMMS (toReal J) i ≤ bundleSum (FK i) (bundle A i) := by
        rw [hFK_sum]
        have h1 : (K : ℝ) * (L * choresMMS (toReal J) i) ≤ (K : ℝ) * bundleValue (toReal J) i A i :=
          mul_le_mul_of_nonneg_left hi_lb hK_pos.le
        have hP0 := bundleSum_nonneg (toReal_nonneg P i) (bundle A i)
        dsimp only [bundleValue] at h1
        linarith
      have hden_pos : 0 < (K : ℝ) * choresMMS (toReal J) i + C := by
        have : 0 < (K : ℝ) * choresMMS (toReal J) i := mul_pos hK_pos (lt_of_lt_of_le hmu_pos (hmuJ i))
        linarith
      have hden : choresMMS FK i ≤ (K : ℝ) * choresMMS (toReal J) i + C := by
        have := (hmms_bounds i).2
        linarith
      calc (K : ℝ) * L * choresMMS (toReal J) i / ((K : ℝ) * choresMMS (toReal J) i + C)
          ≤ bundleSum (FK i) (bundle A i) / ((K : ℝ) * choresMMS (toReal J) i + C) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
        _ ≤ bundleSum (FK i) (bundle A i) / choresMMS FK i :=
            div_le_div_of_nonneg_left (bundleSum_nonneg (toReal_nonneg _ i) _) hm_pos hden
    -- Compare (L - ε) * (1 + C / (K * mu_min)) < K * L * mu_i / (K * mu_i + C)
    have hmui_pos : 0 < choresMMS (toReal J) i := lt_of_lt_of_le hmu_pos (hmuJ i)
    have hden_i_pos : 0 < (K : ℝ) * choresMMS (toReal J) i + C := by nlinarith
    have hKm_pos : 0 < (K : ℝ) * mu_min := mul_pos hK_pos hmu_pos
    have hK_eps : ((2 * L + 1) * C) < (K : ℝ) * (ε * mu_min) := by
      have h2 : 0 ≤ (L * C) / mu_min :=
        div_nonneg (mul_nonneg (by linarith) hC_pos.le) hmu_pos.le
      exact (div_lt_iff₀ (mul_pos hε hmu_pos)).mp (by linarith)
    have h_strict : (L - ε) * (1 + C / ((K : ℝ) * mu_min)) <
        (K : ℝ) * L * choresMMS (toReal J) i / ((K : ℝ) * choresMMS (toReal J) i + C) := by
      have hrew : (L - ε) * (1 + C / ((K : ℝ) * mu_min)) =
          ((L - ε) * ((K : ℝ) * mu_min) + (L - ε) * C) / ((K : ℝ) * mu_min) := by
        field_simp
      rw [hrew, div_lt_div_iff₀ hKm_pos hden_i_pos]
      by_cases hLe : L - ε ≤ 0
      · have lhs_le : ((L - ε) * ((K : ℝ) * mu_min) + (L - ε) * C) *
            ((K : ℝ) * choresMMS (toReal J) i + C) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hden_i_pos.le
        have rhs_pos : 0 < (K : ℝ) * L * choresMMS (toReal J) i * ((K : ℝ) * mu_min) := by
          positivity
        exact lhs_le.trans_lt rhs_pos
      · push Not at hLe
        have hmui_ge : mu_min ≤ choresMMS (toReal J) i := hmuJ i
        have h1 : ((L - ε) * ((K : ℝ) * mu_min) + (L - ε) * C) * ((K : ℝ) * choresMMS (toReal J) i + C)
            = (L - ε) * (K : ℝ) ^ 2 * mu_min * choresMMS (toReal J) i +
              (L - ε) * C * (K : ℝ) * (mu_min + choresMMS (toReal J) i) + (L - ε) * C ^ 2 := by ring
        have h2 : (K : ℝ) * L * choresMMS (toReal J) i * ((K : ℝ) * mu_min)
            = L * (K : ℝ) ^ 2 * mu_min * choresMMS (toReal J) i := by ring
        rw [h1, h2]
        have hb1 : (L - ε) * C * (K : ℝ) * (mu_min + choresMMS (toReal J) i) ≤
            2 * L * C * (K : ℝ) * choresMMS (toReal J) i := by
          calc (L - ε) * C * (K : ℝ) * (mu_min + choresMMS (toReal J) i)
              ≤ L * C * (K : ℝ) * (2 * choresMMS (toReal J) i) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hC_pos.le) hK_pos.le)
                  (by linarith) (by positivity) (by positivity)
            _ = 2 * L * C * (K : ℝ) * choresMMS (toReal J) i := by ring
        have hb2 : (L - ε) * C ^ 2 ≤ C * (K : ℝ) * choresMMS (toReal J) i := by
          have hLC_i : (L - ε) * C ≤ (K : ℝ) * choresMMS (toReal J) i := by
            have : L * C < (K : ℝ) * choresMMS (toReal J) i :=
              hK_LC.trans_le (mul_le_mul_of_nonneg_left hmui_ge hK_pos.le)
            nlinarith
          nlinarith
        have hb3 : (2 * L + 1) * C * (K : ℝ) * choresMMS (toReal J) i <
            ε * (K : ℝ) ^ 2 * mu_min * choresMMS (toReal J) i := by
          have := mul_lt_mul_of_pos_right hK_eps (mul_pos hK_pos hmui_pos)
          linarith
        linarith
    by_cases hLe : L - ε ≤ 0
    · have h1 : (L - ε) * choresAlphaOpt FK ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hLe (zero_le_one.trans (one_le_choresAlphaOpt FK))
      have h2 : (0 : ℝ) < choresLoss A FK := lt_of_lt_of_le zero_lt_one (one_le_choresLoss A FK)
      exact h1.trans_lt h2
    · have hfinal : (L - ε) * choresAlphaOpt FK ≤ (L - ε) * (1 + C / ((K : ℝ) * mu_min)) :=
        mul_le_mul_of_nonneg_left halpha_ub (by linarith)
      exact (hfinal.trans_lt h_strict).trans_le hloss_lb
  rcases hlb A with h1 | h2
  · refine ⟨toReal (refinedF J1 P K), ⟨toReal_nonneg _, ?_⟩,
      key_scale J1 (Or.inl rfl) hwit1 (fun i => (hmu_all i).1) h1⟩
    exact (refinement_sameRanking J1 J2 hdiff K).1
  · refine ⟨toReal (refinedF J2 P K), ⟨toReal_nonneg _, ?_⟩,
      key_scale J2 (Or.inr rfl) hwit2 (fun i => (hmu_all i).2) h2⟩
    exact (refinement_sameRanking J1 J2 hdiff K).2

end CompMMS.LowerCerts

/-! ### Goods limit transfer and concrete lower certificates -/

namespace CompMMS.LowerCerts

open CompMMS

theorem limit_lower_bound_goods {n m : ℕ} [NeZero n]
    (J1 J2 : Fin n → Fin m → ℕ) (hdiff : SingleUnitDiff J1 J2)
    (L : ℝ) (hL : 1 ≤ L)
    (hpos1 : ∀ i, 0 < goodsMMS (toReal J1) i)
    (hpos2 : ∀ i, 0 < goodsMMS (toReal J2) i)
    (hwit1 : ∃ W1 : Allocation n m, goodsAcceptable (toReal J1) 1 W1)
    (hwit2 : ∃ W2 : Allocation n m, goodsAcceptable (toReal J2) 1 W2)
    (hlb : ∀ A : Allocation n m,
      (∃ i, L * bundleValue (toReal J1) i A i ≤ goodsMMS (toReal J1) i) ∨
      (∃ i, L * bundleValue (toReal J2) i A i ≤ goodsMMS (toReal J2) i)) :
    ClassGoodsDistortionAtLeast (inducesRanking (toReal (refinedP J1 J2))) L := by
  let P := refinedP J1 J2
  intro A ε hε
  let M_P : ℝ := ∑ i : Fin n, ∑ e : Fin m, (P i e : ℝ)
  have hMP_nonneg : 0 ≤ M_P := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun e _ => Nat.cast_nonneg _
  have hP_le : ∀ i (S : Finset (Fin m)), bundleSum (toReal P i) S ≤ M_P := by
    intro i S
    calc
      bundleSum (toReal P i) S ≤ ∑ e : Fin m, (P i e : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg fun e => Nat.cast_nonneg _
      _ ≤ M_P := Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun e _ => Nat.cast_nonneg _)
        (Finset.mem_univ i)
  have hnu_min1 : ∃ i0 : Fin n, ∀ i, goodsMMS (toReal J1) i0 ≤ goodsMMS (toReal J1) i := by
    obtain ⟨i0, _, hi0⟩ := Finset.univ.exists_min_image (fun i => goodsMMS (toReal J1) i) Finset.univ_nonempty
    exact ⟨i0, fun i => hi0 i (Finset.mem_univ i)⟩
  have hnu_min2 : ∃ i0 : Fin n, ∀ i, goodsMMS (toReal J2) i0 ≤ goodsMMS (toReal J2) i := by
    obtain ⟨i0, _, hi0⟩ := Finset.univ.exists_min_image (fun i => goodsMMS (toReal J2) i) Finset.univ_nonempty
    exact ⟨i0, fun i => hi0 i (Finset.mem_univ i)⟩
  obtain ⟨i1, hi1⟩ := hnu_min1
  obtain ⟨i2, hi2⟩ := hnu_min2
  let nu_min : ℝ := min (goodsMMS (toReal J1) i1) (goodsMMS (toReal J2) i2)
  have hnu_pos : 0 < nu_min := lt_min (hpos1 i1) (hpos2 i2)
  have hnu_all : ∀ i, nu_min ≤ goodsMMS (toReal J1) i ∧ nu_min ≤ goodsMMS (toReal J2) i :=
    fun i => ⟨(min_le_left _ _).trans (hi1 i), (min_le_right _ _).trans (hi2 i)⟩
  let C : ℝ := M_P + 1
  have hC_pos : 0 < C := by linarith
  obtain ⟨K, hK_real⟩ := exists_nat_gt ((L * (2 * L + 1) * C) / (ε * nu_min) + (L * C) / nu_min + 1)
  have hK_ge1 : 1 ≤ (K : ℝ) := by
    have h1 : 0 ≤ (L * (2 * L + 1) * C) / (ε * nu_min) :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hC_pos.le) (mul_pos hε hnu_pos).le
    have h2 : 0 ≤ (L * C) / nu_min :=
      div_nonneg (mul_nonneg (by linarith) hC_pos.le) hnu_pos.le
    linarith
  have hK_pos : (0 : ℝ) < K := by linarith
  have hK_LC : L * C < (K : ℝ) * nu_min := by
    have h1 : 0 ≤ (L * (2 * L + 1) * C) / (ε * nu_min) :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hC_pos.le) (mul_pos hε hnu_pos).le
    exact (div_lt_iff₀ hnu_pos).mp (by linarith)
  have hK_eps : (L * (2 * L + 1) * C) < (K : ℝ) * (ε * nu_min) := by
    have h2 : 0 ≤ (L * C) / nu_min :=
      div_nonneg (mul_nonneg (by linarith) hC_pos.le) hnu_pos.le
    exact (div_lt_iff₀ (mul_pos hε hnu_pos)).mp (by linarith)
  have key_scale : ∀ {J : Fin n → Fin m → ℕ},
      (∃ W : Allocation n m, goodsAcceptable (toReal J) 1 W) →
      (∀ i, nu_min ≤ goodsMMS (toReal J) i) →
      (∃ i, L * bundleValue (toReal J) i A i ≤ goodsMMS (toReal J) i) →
      ((L - ε : ℝ) : WithTop ℝ) * goodsAlphaOpt (toReal (refinedF J P K)) <
        goodsLoss A (toReal (refinedF J P K)) := by
    intro J ⟨W, hW⟩ hnuJ ⟨i, hi_lb⟩
    let FK := toReal (refinedF J P K)
    have hFK_sum (k : Fin n) (S : Finset (Fin m)) :
        bundleSum (FK k) S = (K : ℝ) * bundleSum (toReal J k) S + bundleSum (toReal P k) S := by
      simp only [FK, toReal, refinedF, bundleSum]
      push_cast
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    have hmms_bounds (k : Fin n) :
        (K : ℝ) * goodsMMS (toReal J) k ≤ goodsMMS FK k ∧
        goodsMMS FK k ≤ (K : ℝ) * goodsMMS (toReal J) k + M_P := by
      constructor
      · obtain ⟨Q, hQ⟩ := exists_goodsMMS_partition (toReal J) k
        refine le_trans ?_ (min_le_goodsMMS FK k Q)
        refine le_ciInf fun j => ?_
        dsimp only [bundleValue]
        rw [hFK_sum]
        have hQj : goodsMMS (toReal J) k ≤ bundleValue (toReal J) k Q j := by
          rw [← hQ]
          exact ciInf_le (Finite.bddBelow_range _) j
        dsimp only [bundleValue] at hQj
        have hP0 := bundleSum_nonneg (toReal_nonneg P k) (bundle Q j)
        linarith [mul_le_mul_of_nonneg_left hQj hK_pos.le]
      · refine ciSup_le fun Q => ?_
        obtain ⟨j, hj⟩ : ∃ j, bundleValue (toReal J) k Q j ≤ goodsMMS (toReal J) k := by
          by_contra! hlt
          obtain ⟨jmin, hjmin⟩ := exists_eq_ciInf_of_finite (f := fun j => bundleValue (toReal J) k Q j)
          have : goodsMMS (toReal J) k < ⨅ j, bundleValue (toReal J) k Q j := hjmin ▸ hlt jmin
          exact (not_le_of_gt this) (min_le_goodsMMS (toReal J) k Q)
        refine (ciInf_le (Finite.bddBelow_range _) j).trans ?_
        dsimp only [bundleValue] at hj ⊢
        rw [hFK_sum]
        linarith [mul_le_mul_of_nonneg_left hj hK_pos.le, hP_le k (bundle Q j)]
    have halpha_ub : goodsAlphaOpt FK ≤ ((1 + C / ((K : ℝ) * nu_min) : ℝ) : WithTop ℝ) := by
      refine (Finset.inf'_le _ (Finset.mem_univ W)).trans ?_
      refine (goodsLoss_le_iff (toReal_nonneg _) ?_ W).mpr ?_
      · have : 0 ≤ C / ((K : ℝ) * nu_min) := div_nonneg hC_pos.le (mul_pos hK_pos hnu_pos).le
        linarith
      · intro k
        have hWk := hW k
        rw [one_mul] at hWk
        dsimp only [bundleValue] at hWk ⊢
        rw [hFK_sum]
        have hub_k := (hmms_bounds k).2
        have hnuk : nu_min ≤ goodsMMS (toReal J) k := hnuJ k
        have hKm_pos : 0 < (K : ℝ) * nu_min := mul_pos hK_pos hnu_pos
        have hdiv : M_P ≤ (C / ((K : ℝ) * nu_min)) * ((K : ℝ) * goodsMMS (toReal J) k) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hKm_pos]
          nlinarith [mul_le_mul_of_nonneg_left hnuk hK_pos.le]
        have hmul_k := mul_le_mul_of_nonneg_left hWk hK_pos.le
        have hC_pos_fac : 0 ≤ C / ((K : ℝ) * nu_min) :=
          div_nonneg hC_pos.le hKm_pos.le
        have hP_nn := bundleSum_nonneg (toReal_nonneg P k) (bundle W k)
        have h1_pos : 0 ≤ 1 + C / ((K : ℝ) * nu_min) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hP_nn h1_pos]
    by_cases hLe : L - ε ≤ 0
    · have h_nonpos : ((L - ε : ℝ) : WithTop ℝ) * goodsAlphaOpt FK ≤ ((0 : ℝ) : WithTop ℝ) := by
        -- Case split on whether goodsAlphaOpt FK is ⊤ or finite!
        -- Actually, since halpha_ub shows goodsAlphaOpt FK <= coe(...), goodsAlphaOpt FK is finite!
        have hfin : ∃ r : ℝ, 1 ≤ r ∧ r ≤ 1 + C / ((K : ℝ) * nu_min) ∧
            goodsAlphaOpt FK = (r : WithTop ℝ) := by
          cases hopt : goodsAlphaOpt FK with
          | top =>
            exfalso
            rw [hopt] at halpha_ub
            exact not_le_of_gt (WithTop.coe_lt_top _) halpha_ub
          | coe r =>
            refine ⟨r, ?_, ?_, rfl⟩
            · exact WithTop.coe_le_coe.mp (hopt ▸ one_le_goodsAlphaOpt FK)
            · exact WithTop.coe_le_coe.mp (hopt ▸ halpha_ub)
        obtain ⟨r, hr1, _, hr_eq⟩ := hfin
        rw [hr_eq, ← WithTop.coe_mul, WithTop.coe_le_coe]
        exact mul_nonpos_of_nonpos_of_nonneg hLe (zero_le_one.trans hr1)
      have h_pos : ((0 : ℝ) : WithTop ℝ) < goodsLoss A FK :=
        (WithTop.coe_lt_coe.mpr zero_lt_one).trans_le (one_le_goodsLoss A FK)
      exact h_nonpos.trans_lt h_pos
    · push Not at hLe
      have h_coe_pos : (0 : ℝ) ≤ L - ε := hLe.le
      have hfinal : ((L - ε : ℝ) : WithTop ℝ) * goodsAlphaOpt FK ≤
          (((L - ε) * (1 + C / ((K : ℝ) * nu_min)) : ℝ) : WithTop ℝ) := by
        cases hopt : goodsAlphaOpt FK with
        | top =>
          exfalso; rw [hopt] at halpha_ub; exact not_le_of_gt (WithTop.coe_lt_top _) halpha_ub
        | coe r =>
          rw [← WithTop.coe_mul, WithTop.coe_le_coe]
          exact mul_le_mul_of_nonneg_left (WithTop.coe_le_coe.mp (hopt ▸ halpha_ub)) h_coe_pos
      have hnui_pos : 0 < goodsMMS (toReal J) i := lt_of_lt_of_le hnu_pos (hnuJ i)
      have hnu_fk_pos : 0 < goodsMMS FK i := by
        have := (hmms_bounds i).1
        have : 0 < (K : ℝ) * goodsMMS (toReal J) i := mul_pos hK_pos hnui_pos
        linarith
      have h_strict : (L - ε) * (1 + C / ((K : ℝ) * nu_min)) <
          (K : ℝ) * goodsMMS (toReal J) i / ((K : ℝ) * bundleValue (toReal J) i A i + C) := by
        have hden_pos : 0 < (K : ℝ) * bundleValue (toReal J) i A i + C := by
          have := bundleValue_nonneg (toReal_nonneg J) i A i
          nlinarith
        have hKm_pos : 0 < (K : ℝ) * nu_min := mul_pos hK_pos hnu_pos
        have hrew : (L - ε) * (1 + C / ((K : ℝ) * nu_min)) =
            ((L - ε) * ((K : ℝ) * nu_min) + (L - ε) * C) / ((K : ℝ) * nu_min) := by
          field_simp
        rw [hrew, div_lt_div_iff₀ hKm_pos hden_pos]
        dsimp only [bundleValue] at hi_lb ⊢
        -- (L - ε) * K * nu_min * (K * v + C) + (L - ε) * C * (K * v + C)
        -- <= (L - ε) * K^2 * nu_min * v + 2 * L * C * K * nu_i + L * C^2
        --Wait: if v = 0, LHS = (L-ε)*K*nu_min*C + (L-ε)*C^2, RHS = K^2 * nu_i * nu_min!
        -- Since L*K*v <= nu_i and nu_min <= nu_i:
        have h1 : ((L - ε) * ((K : ℝ) * nu_min) + (L - ε) * C) *
              ((K : ℝ) * bundleSum (toReal J i) (bundle A i) + C) =
            (L - ε) * (K : ℝ) ^ 2 * nu_min * bundleSum (toReal J i) (bundle A i) +
            (L - ε) * C * (K : ℝ) * (nu_min + bundleSum (toReal J i) (bundle A i)) +
            (L - ε) * C ^ 2 := by ring
        have h2 : (K : ℝ) * goodsMMS (toReal J) i * ((K : ℝ) * nu_min) =
            (K : ℝ) ^ 2 * nu_min * goodsMMS (toReal J) i := by ring
        rw [h1, h2]
        have hLv : L * bundleSum (toReal J i) (bundle A i) ≤ goodsMMS (toReal J) i := hi_lb
        have hv_nn := bundleSum_nonneg (toReal_nonneg J i) (bundle A i)
        have h_main : (L - ε) * (K : ℝ) ^ 2 * nu_min * bundleSum (toReal J i) (bundle A i) ≤
            (K : ℝ) ^ 2 * nu_min * goodsMMS (toReal J) i -
              ε * (K : ℝ) ^ 2 * nu_min * bundleSum (toReal J i) (bundle A i) := by
          nlinarith [mul_le_mul_of_nonneg_left hLv (by positivity : 0 ≤ (K : ℝ) ^ 2 * nu_min)]
        -- Wait: when v = 0, ε * K^2 * nu_min * v = 0! We need ε * K^2 * nu_min * nu_i!
        -- Better bound: (L - ε) * v = L * v - ε * v? No! Since L * v <= nu_i and L >= 1:
        -- (L - ε) * v <= (L - ε) * nu_i / L = (1 - ε / L) * nu_i <= nu_i - (ε / L) * nu_i?
        -- Even simpler: (L - ε) * L * v <= (L - ε) * nu_i, wait L >= 1 so L * K^2 * nu_min * ...
        -- Wait: why not bound (L - ε) * v <= nu_i - ε * v? That is NOT strictly smaller than nu_i when v = 0!
        -- Wait: when v = 0, RHS is K^2 * nu_min * nu_i, while (L-ε) * K^2 * nu_min * 0 = 0!
        have hL_pos : 0 < L := by linarith
        have h_term1 : L * ((L - ε) * (K : ℝ) ^ 2 * nu_min * bundleSum (toReal J i) (bundle A i)) ≤
            (L - ε) * (K : ℝ) ^ 2 * nu_min * goodsMMS (toReal J) i := by
          have : L * ((L - ε) * (K : ℝ) ^ 2 * nu_min * bundleSum (toReal J i) (bundle A i)) =
              (L - ε) * (K : ℝ) ^ 2 * nu_min * (L * bundleSum (toReal J i) (bundle A i)) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hLv (by positivity)
        have h_v_le : bundleSum (toReal J i) (bundle A i) ≤ goodsMMS (toReal J) i := by nlinarith
        have h_cross1 : (L - ε) * C * (K : ℝ) * (nu_min + bundleSum (toReal J i) (bundle A i)) ≤
            2 * L * C * (K : ℝ) * goodsMMS (toReal J) i := by
          have h_sum_nn : 0 ≤ nu_min + bundleSum (toReal J i) (bundle A i) := by positivity
          calc (L - ε) * C * (K : ℝ) * (nu_min + bundleSum (toReal J i) (bundle A i))
              ≤ L * C * (K : ℝ) * (2 * goodsMMS (toReal J) i) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hC_pos.le) hK_pos.le)
                  (by linarith [hnuJ i]) h_sum_nn (by positivity)
            _ = 2 * L * C * (K : ℝ) * goodsMMS (toReal J) i := by ring
        have h_cross2 : (L - ε) * C ^ 2 ≤ C * (K : ℝ) * goodsMMS (toReal J) i := by
          have hLC_i : (L - ε) * C ≤ (K : ℝ) * goodsMMS (toReal J) i := by
            have : L * C < (K : ℝ) * goodsMMS (toReal J) i :=
              hK_LC.trans_le (mul_le_mul_of_nonneg_left (hnuJ i) hK_pos.le)
            nlinarith
          nlinarith
        have h_eps_mul : L * (2 * L + 1) * C * (K : ℝ) * goodsMMS (toReal J) i <
            ε * (K : ℝ) ^ 2 * nu_min * goodsMMS (toReal J) i := by
          have := mul_lt_mul_of_pos_right hK_eps (mul_pos hK_pos hnui_pos)
          linarith
        refine lt_of_mul_lt_mul_left ?_ hL_pos.le
        have h_mul1 := mul_le_mul_of_nonneg_left h_cross1 hL_pos.le
        have h_mul2 := mul_le_mul_of_nonneg_left h_cross2 hL_pos.le
        linarith
      have hloss_lb : (((K : ℝ) * goodsMMS (toReal J) i /
          ((K : ℝ) * bundleValue (toReal J) i A i + C) : ℝ) : WithTop ℝ) ≤ goodsLoss A FK := by
        refine le_trans ?_ (Finset.le_sup' (goodsAgentLoss FK A) (Finset.mem_univ i))
        unfold goodsAgentLoss
        have hnot_mu : ¬ goodsMMS FK i ≤ 0 := not_le_of_gt hnu_fk_pos
        simp only [hnot_mu, ↓reduceIte]
        by_cases hval : bundleValue FK i A i ≤ 0
        · simp only [hval, ↓reduceIte]
          exact le_top
        · simp only [hval, ↓reduceIte, WithTop.coe_le_coe]
          have hval_pos : 0 < bundleValue FK i A i := lt_of_not_ge hval
          refine le_trans ?_ (le_max_right _ _)
          have hden_pos : 0 < (K : ℝ) * bundleValue (toReal J) i A i + C := by
            have := bundleValue_nonneg (toReal_nonneg J) i A i
            nlinarith
          have hden_le : bundleValue FK i A i ≤ (K : ℝ) * bundleValue (toReal J) i A i + C := by
            dsimp only [bundleValue]
            rw [hFK_sum]
            linarith [hP_le i (bundle A i)]
          have hnum_le : (K : ℝ) * goodsMMS (toReal J) i ≤ goodsMMS FK i := (hmms_bounds i).1
          calc (K : ℝ) * goodsMMS (toReal J) i / ((K : ℝ) * bundleValue (toReal J) i A i + C)
              ≤ goodsMMS FK i / ((K : ℝ) * bundleValue (toReal J) i A i + C) :=
                div_le_div_of_nonneg_right hnum_le hden_pos.le
            _ ≤ goodsMMS FK i / bundleValue FK i A i :=
                div_le_div_of_nonneg_left hnu_fk_pos.le hval_pos hden_le
      exact (hfinal.trans_lt (WithTop.coe_lt_coe.mpr h_strict)).trans_le hloss_lb
  rcases hlb A with h1 | h2
  · refine ⟨toReal (refinedF J1 P K), ⟨toReal_nonneg _, ?_⟩,
      key_scale hwit1 (fun i => (hnu_all i).1) h1⟩
    exact (refinement_sameRanking J1 J2 hdiff K).1
  · refine ⟨toReal (refinedF J2 P K), ⟨toReal_nonneg _, ?_⟩,
      key_scale hwit2 (fun i => (hnu_all i).2) h2⟩
    exact (refinement_sameRanking J1 J2 hdiff K).2

end CompMMS.LowerCerts

/-! ### Bitmask-to-Finset Bridge and Concrete Lower-Bound Certificates -/

namespace CompMMS.LowerCerts

open CompMMS

private theorem testBit_two_pow_add_of_false {x k j : ℕ} (hk : x.testBit k = false) :
    (2 ^ k + x).testBit j = if j = k then true else x.testBit j := by
  have hdiv : (x / 2 ^ k) % 2 = 0 := by
    simpa [Nat.testBit_eq_decide_div_mod_eq] using hk
  rcases Nat.lt_trichotomy j k with hlt | rfl | hgt
  · simp only [ne_of_lt hlt, ↓reduceIte]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    have hk_eq : k = j + (d + 1) := by omega
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = (2 ^ d * 2) * 2 ^ j := by rw [hk_eq, Nat.pow_add, Nat.pow_succ]; ring
    rw [hpow, add_comm ((2 ^ d * 2) * 2 ^ j) x,
      Nat.add_mul_div_right x (2 ^ d * 2) (Nat.pow_pos (by omega))]
    simp [Nat.add_mod]
  · simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hadd : (2 ^ j + x) / 2 ^ j = x / 2 ^ j + 1 := by
      rw [add_comm]
      nth_rw 1 [← one_mul (2 ^ j)]
      rw [Nat.add_mul_div_right x 1 (Nat.pow_pos (by omega))]
    rw [hadd]
    simp [Nat.add_mod, hdiv]
  · simp only [ne_of_gt hgt, ↓reduceIte]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
    have hj_eq : j = k + (d + 1) := by omega
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hj_eq]
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    have hadd : (2 ^ k + x) / 2 ^ k = x / 2 ^ k + 1 := by
      rw [add_comm]
      nth_rw 1 [← one_mul (2 ^ k)]
      rw [Nat.add_mul_div_right x 1 (Nat.pow_pos (by omega))]
    rw [hadd]
    obtain ⟨q, hq⟩ : ∃ q, x / 2 ^ k = 2 * q := ⟨(x / 2 ^ k) / 2, by omega⟩
    rw [hq, Nat.pow_succ']
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    have h1 : (2 * q + 1) / 2 = q := by omega
    have h2 : (2 * q) / 2 = q := by omega
    rw [h1, h2]

theorem testBit_binWeight {m : ℕ} (S : Finset (Fin m)) (k : ℕ) :
    (binWeight S).testBit k = decide (∃ e ∈ S, e.val = k) := by
  induction S using Finset.induction_on generalizing k with
  | empty => simp [binWeight]
  | @insert e0 S he0 ih =>
    have hbw : binWeight (insert e0 S) = 2 ^ e0.val + binWeight S := by
      simp [binWeight, Finset.sum_insert he0]
    have hfalse : (binWeight S).testBit e0.val = false := by
      rw [ih e0.val]
      simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro e he heq
      exact he0 (Fin.ext heq.symm ▸ he)
    rw [hbw, testBit_two_pow_add_of_false hfalse, ih k]
    by_cases hk : k = e0.val
    · subst hk; simp
    · simp only [hk, ↓reduceIte, Finset.mem_insert, decide_eq_decide]
      constructor
      · rintro ⟨e, he, rfl⟩; exact ⟨e, Or.inr he, rfl⟩
      · rintro ⟨e, rfl | he, heq⟩
        · exact absurd heq.symm hk
        · exact ⟨e, he, heq⟩

def maskCost {m : ℕ} (c : Fin m → ℕ) (mask : ℕ) : ℕ :=
  ∑ e : Fin m, if mask.testBit e.val then c e else 0

theorem maskCost_binWeight {m : ℕ} (c : Fin m → ℕ) (S : Finset (Fin m)) :
    maskCost c (binWeight S) = bundleSumNat c S := by
  unfold maskCost bundleSumNat
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, testBit_binWeight, decide_eq_true_eq]
  constructor
  · rintro ⟨e', he', heq⟩
    exact (Fin.ext heq) ▸ he'
  · intro he
    exact ⟨e, he, rfl⟩

theorem binWeight_univ (m : ℕ) : binWeight (Finset.univ : Finset (Fin m)) = 2 ^ m - 1 := by
  unfold binWeight
  have hmap : ∑ e : Fin m, 2 ^ e.val = ∑ k ∈ Finset.range m, 2 ^ k := by
    refine Finset.sum_bij (fun e _ => e.val) ?_ ?_ ?_ ?_
    · intro e _; exact Finset.mem_range.mpr e.isLt
    · intro a _ b _ h; exact Fin.ext h
    · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hgeom : ∀ k : ℕ, ∑ i ∈ Finset.range k, 2 ^ i = 2 ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      omega
  rw [hmap, hgeom m]

theorem binWeight_disjoint_land {m : ℕ} {S T : Finset (Fin m)} (h : Disjoint S T) :
    binWeight S &&& binWeight T = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
  by_contra hboth
  simp only [not_or, Bool.not_eq_false] at hboth
  rw [testBit_binWeight, testBit_binWeight] at hboth
  simp only [decide_eq_true_eq] at hboth
  obtain ⟨⟨e1, he1, rfl⟩, ⟨e2, he2, heq⟩⟩ := hboth
  have he : e1 = e2 := Fin.ext heq.symm
  exact Finset.disjoint_left.mp h he1 (he ▸ he2)

theorem binWeight_partition_sum {n m : ℕ} (A : Allocation n m) :
    ∑ j : Fin n, binWeight (bundle A j) = 2 ^ m - 1 := by
  calc
    ∑ j : Fin n, binWeight (bundle A j) = ∑ j : Fin n, ∑ e ∈ bundle A j, 2 ^ e.val := rfl
    _ = ∑ e : Fin m, 2 ^ e.val := sum_bundles (fun e : Fin m => 2 ^ e.val) A
    _ = 2 ^ m - 1 := binWeight_univ m

theorem bundle_disjoint {n m : ℕ} (A : Allocation n m) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (bundle A i) (bundle A j) := by
  rw [Finset.disjoint_left]
  intro e hi hj
  simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact hij (hi.symm.trans hj)

private theorem list_sum_toFinset {α : Type*} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (f : α → ℕ) : (L.map f).sum = ∑ x ∈ L.toFinset, f x := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.nodup_cons] at hnd
    simp [Finset.sum_insert, List.mem_toFinset, hnd.1, ih hnd.2]

theorem list_sum_eq_bundleSumNat {n m : ℕ} (L : List (Fin m)) (hnd : L.Nodup)
    (hmem : ∀ e : Fin m, e ∈ L) (c : Fin m → ℕ) (A : Allocation n m) (i : Fin n) :
    (L.map fun e => if A e = i then c e else 0).sum = bundleSumNat c (bundle A i) := by
  rw [list_sum_toFinset L hnd]
  have huniv : L.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun e => List.mem_toFinset.mpr (hmem e)
  rw [huniv]
  unfold bundleSumNat bundle
  rw [Finset.sum_filter]

def min3 (a b c : ℕ) : ℕ := min a (min b c)
def min4 (a b c d : ℕ) : ℕ := min a (min b (min c d))
def max3 (a b c : ℕ) : ℕ := max a (max b c)
def max4 (a b c d : ℕ) : ℕ := max a (max b (max c d))

def min3Sum : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (a, b, c) :: xs => min3 a b c + min3Sum xs

def prepLe3 : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ)
  | [] => []
  | (a, b, c) :: xs => (a, b, c, min3 a b c + min3Sum xs) :: prepLe3 xs

def noCoverLe3Go : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => false
  | (a, b, c, s) :: xs, r0, r1, r2 =>
    if r0 + r1 + r2 < s then true
    else
      (r0 < a || noCoverLe3Go xs (r0 - a) r1 r2) &&
      (r1 < b || noCoverLe3Go xs r0 (r1 - b) r2) &&
      (r2 < c || noCoverLe3Go xs r0 r1 (r2 - c))

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp

private theorem min3Sum_le {m : ℕ} (L : List (Fin m)) (c0 c1 c2 : Fin m → ℕ) (A : Allocation 3 m) :
    min3Sum (L.map fun e => (c0 e, c1 e, c2 e)) ≤
      (L.map fun e => if A e = 0 then c0 e else 0).sum +
      (L.map fun e => if A e = 1 then c1 e else 0).sum +
      (L.map fun e => if A e = 2 then c2 e else 0).sum := by
  induction L with
  | nil => simp [min3Sum]
  | cons e es ih =>
    simp only [List.map_cons, min3Sum, List.sum_cons]
    have hstep : min3 (c0 e) (c1 e) (c2 e) ≤
        (if A e = 0 then c0 e else 0) + (if A e = 1 then c1 e else 0) +
        (if A e = 2 then c2 e else 0) := by
      rcases fin3_cases (A e) with ha | ha | ha <;> simp [ha, min3]
    omega

private theorem noCoverLe3Go_sound {m : ℕ} (L : List (Fin m)) (c0 c1 c2 : Fin m → ℕ)
    (A : Allocation 3 m) :
    ∀ r0 r1 r2,
      noCoverLe3Go (prepLe3 (L.map fun e => (c0 e, c1 e, c2 e))) r0 r1 r2 = true →
      ¬ ((L.map fun e => if A e = 0 then c0 e else 0).sum ≤ r0 ∧
         (L.map fun e => if A e = 1 then c1 e else 0).sum ≤ r1 ∧
         (L.map fun e => if A e = 2 then c2 e else 0).sum ≤ r2) := by
  induction L with
  | nil => simp [prepLe3, noCoverLe3Go]
  | cons e es ih =>
    intro r0 r1 r2 hchk ⟨h0, h1, h2⟩
    simp only [List.map_cons, prepLe3, noCoverLe3Go, List.sum_cons] at hchk h0 h1 h2
    split_ifs at hchk with hlt
    · have hsum := min3Sum_le (e :: es) c0 c1 c2 A
      simp only [List.map_cons, min3Sum, List.sum_cons] at hsum
      omega
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hchk0, hchk1⟩, hchk2⟩
      rcases fin3_cases (A e) with ha | ha | ha
      · simp only [ha, ↓reduceIte, Fin.reduceEq, Nat.zero_add] at h0 h1 h2
        rcases hchk0 with hbad | hrec
        · omega
        · exact ih (r0 - c0 e) r1 r2 hrec ⟨by omega, h1, h2⟩
      · simp only [ha, ↓reduceIte, Fin.reduceEq, Nat.zero_add] at h0 h1 h2
        rcases hchk1 with hbad | hrec
        · omega
        · exact ih r0 (r1 - c1 e) r2 hrec ⟨h0, by omega, h2⟩
      · simp only [ha, ↓reduceIte, Fin.reduceEq, Nat.zero_add] at h0 h1 h2
        rcases hchk2 with hbad | hrec
        · omega
        · exact ih r0 r1 (r2 - c2 e) hrec ⟨h0, h1, by omega⟩

theorem no_three_way_cover_bb {m : ℕ} (L : List (Fin m)) (hnd : L.Nodup) (hmem : ∀ e : Fin m, e ∈ L)
    {c0 c1 c2 : Fin m → ℕ} {t0 t1 t2 : ℕ}
    (htest : noCoverLe3Go (prepLe3 (L.map fun e => (c0 e, c1 e, c2 e))) t0 t1 t2 = true)
    (A : Allocation 3 m) :
    ¬ (bundleSumNat c0 (bundle A 0) ≤ t0 ∧
       bundleSumNat c1 (bundle A 1) ≤ t1 ∧
       bundleSumNat c2 (bundle A 2) ≤ t2) := by
  rintro ⟨h0, h1, h2⟩
  rw [← list_sum_eq_bundleSumNat L hnd hmem c0 A 0] at h0
  rw [← list_sum_eq_bundleSumNat L hnd hmem c1 A 1] at h1
  rw [← list_sum_eq_bundleSumNat L hnd hmem c2 A 2] at h2
  exact noCoverLe3Go_sound L c0 c1 c2 A t0 t1 t2 htest ⟨h0, h1, h2⟩

def min4Sum : List (ℕ × ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (a, b, c, d) :: xs => min4 a b c d + min4Sum xs

def prepLe4 : List (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ)
  | [] => []
  | (a, b, c, d) :: xs => (a, b, c, d, min4 a b c d + min4Sum xs) :: prepLe4 xs

def noCoverLe4Go : List (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _ => false
  | (a, b, c, d, s) :: xs, r0, r1, r2, r3 =>
    if r0 + r1 + r2 + r3 < s then true
    else
      (r0 < a || noCoverLe4Go xs (r0 - a) r1 r2 r3) &&
      (r1 < b || noCoverLe4Go xs r0 (r1 - b) r2 r3) &&
      (r2 < c || noCoverLe4Go xs r0 r1 (r2 - c) r3) &&
      (r3 < d || noCoverLe4Go xs r0 r1 r2 (r3 - d))

private theorem min4Sum_le {m : ℕ} (L : List (Fin m)) (c0 c1 c2 c3 : Fin m → ℕ) (A : Allocation 4 m) :
    min4Sum (L.map fun e => (c0 e, c1 e, c2 e, c3 e)) ≤
      (L.map fun e => if A e = 0 then c0 e else 0).sum +
      (L.map fun e => if A e = 1 then c1 e else 0).sum +
      (L.map fun e => if A e = 2 then c2 e else 0).sum +
      (L.map fun e => if A e = 3 then c3 e else 0).sum := by
  induction L with
  | nil => simp [min4Sum]
  | cons e es ih =>
    simp only [List.map_cons, min4Sum, List.sum_cons]
    have hstep : min4 (c0 e) (c1 e) (c2 e) (c3 e) ≤
        (if A e = 0 then c0 e else 0) + (if A e = 1 then c1 e else 0) +
        (if A e = 2 then c2 e else 0) + (if A e = 3 then c3 e else 0) := by
      rcases fin4_cases (A e) with ha | ha | ha | ha <;> simp [ha, min4]
    omega

private theorem noCoverLe4Go_sound {m : ℕ} (L : List (Fin m)) (c0 c1 c2 c3 : Fin m → ℕ)
    (A : Allocation 4 m) :
    ∀ r0 r1 r2 r3,
      noCoverLe4Go (prepLe4 (L.map fun e => (c0 e, c1 e, c2 e, c3 e))) r0 r1 r2 r3 = true →
      ¬ ((L.map fun e => if A e = 0 then c0 e else 0).sum ≤ r0 ∧
         (L.map fun e => if A e = 1 then c1 e else 0).sum ≤ r1 ∧
         (L.map fun e => if A e = 2 then c2 e else 0).sum ≤ r2 ∧
         (L.map fun e => if A e = 3 then c3 e else 0).sum ≤ r3) := by
  induction L with
  | nil => simp [prepLe4, noCoverLe4Go]
  | cons e es ih =>
    intro r0 r1 r2 r3 hchk ⟨h0, h1, h2, h3⟩
    simp only [List.map_cons, prepLe4, noCoverLe4Go, List.sum_cons] at hchk h0 h1 h2 h3
    split_ifs at hchk with hlt
    · have hsum := min4Sum_le (e :: es) c0 c1 c2 c3 A
      simp only [List.map_cons, min4Sum, List.sum_cons] at hsum
      omega
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨hchk0, hchk1⟩, hchk2⟩, hchk3⟩
      rcases fin4_cases (A e) with ha | ha | ha | ha
      · simp only [ha, ↓reduceIte, Fin.reduceEq, Nat.zero_add] at h0 h1 h2 h3
        rcases hchk0 with hbad | hrec
        · omega
        · exact ih (r0 - c0 e) r1 r2 r3 hrec ⟨by omega, h1, h2, h3⟩
      · simp only [ha, ↓reduceIte, Fin.reduceEq, Nat.zero_add] at h0 h1 h2 h3
        rcases hchk1 with hbad | hrec
        · omega
        · exact ih r0 (r1 - c1 e) r2 r3 hrec ⟨h0, by omega, h2, h3⟩
      · simp only [ha, ↓reduceIte, Fin.reduceEq, Nat.zero_add] at h0 h1 h2 h3
        rcases hchk2 with hbad | hrec
        · omega
        · exact ih r0 r1 (r2 - c2 e) r3 hrec ⟨h0, h1, by omega, h3⟩
      · simp only [ha, ↓reduceIte, Fin.reduceEq, Nat.zero_add] at h0 h1 h2 h3
        rcases hchk3 with hbad | hrec
        · omega
        · exact ih r0 r1 r2 (r3 - c3 e) hrec ⟨h0, h1, h2, by omega⟩

theorem no_four_way_cover_bb {m : ℕ} (L : List (Fin m)) (hnd : L.Nodup) (hmem : ∀ e : Fin m, e ∈ L)
    {c0 c1 c2 c3 : Fin m → ℕ} {t0 t1 t2 t3 : ℕ}
    (htest : noCoverLe4Go (prepLe4 (L.map fun e => (c0 e, c1 e, c2 e, c3 e))) t0 t1 t2 t3 = true)
    (A : Allocation 4 m) :
    ¬ (bundleSumNat c0 (bundle A 0) ≤ t0 ∧
       bundleSumNat c1 (bundle A 1) ≤ t1 ∧
       bundleSumNat c2 (bundle A 2) ≤ t2 ∧
       bundleSumNat c3 (bundle A 3) ≤ t3) := by
  rintro ⟨h0, h1, h2, h3⟩
  rw [← list_sum_eq_bundleSumNat L hnd hmem c0 A 0] at h0
  rw [← list_sum_eq_bundleSumNat L hnd hmem c1 A 1] at h1
  rw [← list_sum_eq_bundleSumNat L hnd hmem c2 A 2] at h2
  rw [← list_sum_eq_bundleSumNat L hnd hmem c3 A 3] at h3
  exact noCoverLe4Go_sound L c0 c1 c2 c3 A t0 t1 t2 t3 htest ⟨h0, h1, h2, h3⟩

def sums3 : List (ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ
  | [] => (0, 0, 0, 0)
  | (a, b, c) :: xs =>
    let (s, s0, s1, s2) := sums3 xs
    (max3 a b c + s, a + s0, b + s1, c + s2)

def prepGe3 : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
  | [] => []
  | (a, b, c) :: xs =>
    let (s, s0, s1, s2) := sums3 xs
    (a, b, c, max3 a b c + s, a + s0, b + s1, c + s2) :: prepGe3 xs

def noCoverGe3Go : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], d0, d1, d2 => !(d0 == 0 && d1 == 0 && d2 == 0)
  | (a, b, c, s, s0, s1, s2) :: xs, d0, d1, d2 =>
    if s0 < d0 || s1 < d1 || s2 < d2 || s < d0 + d1 + d2 then true
    else
      noCoverGe3Go xs (d0 - a) d1 d2 &&
      noCoverGe3Go xs d0 (d1 - b) d2 &&
      noCoverGe3Go xs d0 d1 (d2 - c)

private theorem sums3_ge {m : ℕ} (L : List (Fin m)) (c0 c1 c2 : Fin m → ℕ) (A : Allocation 3 m) :
    let (s, s0, s1, s2) := sums3 (L.map fun e => (c0 e, c1 e, c2 e))
    (L.map fun e => if A e = 0 then c0 e else 0).sum ≤ s0 ∧
    (L.map fun e => if A e = 1 then c1 e else 0).sum ≤ s1 ∧
    (L.map fun e => if A e = 2 then c2 e else 0).sum ≤ s2 ∧
    (L.map fun e => if A e = 0 then c0 e else 0).sum +
    (L.map fun e => if A e = 1 then c1 e else 0).sum +
    (L.map fun e => if A e = 2 then c2 e else 0).sum ≤ s := by
  induction L with
  | nil => simp [sums3]
  | cons e es ih =>
    simp only [List.map_cons, sums3, List.sum_cons]
    rcases hss : sums3 (es.map fun e => (c0 e, c1 e, c2 e)) with ⟨s, s0, s1, s2⟩
    rw [hss] at ih
    dsimp only at ih
    rcases ih with ⟨ih0, ih1, ih2, ihsum⟩
    rcases fin3_cases (A e) with ha | ha | ha <;>
      simp only [ha, ↓reduceIte, Fin.reduceEq, Nat.zero_add, max3] <;>
      omega

private theorem noCoverGe3Go_sound {m : ℕ} (L : List (Fin m)) (c0 c1 c2 : Fin m → ℕ)
    (A : Allocation 3 m) :
    ∀ d0 d1 d2,
      noCoverGe3Go (prepGe3 (L.map fun e => (c0 e, c1 e, c2 e))) d0 d1 d2 = true →
      ¬ (d0 ≤ (L.map fun e => if A e = 0 then c0 e else 0).sum ∧
         d1 ≤ (L.map fun e => if A e = 1 then c1 e else 0).sum ∧
         d2 ≤ (L.map fun e => if A e = 2 then c2 e else 0).sum) := by
  induction L with
  | nil =>
    intro d0 d1 d2 hchk ⟨h0, h1, h2⟩
    simp only [List.map_nil, List.sum_nil] at h0 h1 h2
    obtain ⟨rfl, rfl, rfl⟩ : d0 = 0 ∧ d1 = 0 ∧ d2 = 0 := ⟨by omega, by omega, by omega⟩
    simp [prepGe3, noCoverGe3Go] at hchk
  | cons e es ih =>
    intro d0 d1 d2 hchk ⟨h0, h1, h2⟩
    simp only [List.map_cons, prepGe3, noCoverGe3Go, List.sum_cons] at hchk h0 h1 h2
    rcases hss : sums3 (es.map fun e => (c0 e, c1 e, c2 e)) with ⟨s, s0, s1, s2⟩
    rw [hss] at hchk
    dsimp only at hchk
    split_ifs at hchk with hlt
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hlt
      have hge := sums3_ge (e :: es) c0 c1 c2 A
      simp only [List.map_cons, sums3, List.sum_cons] at hge
      rw [hss] at hge
      dsimp only at hge
      omega
    · simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨hchk0, hchk1⟩, hchk2⟩
      rcases fin3_cases (A e) with ha | ha | ha
      · simp only [ha, ↓reduceIte, Fin.reduceEq, Nat.zero_add] at h0 h1 h2
        exact ih (d0 - c0 e) d1 d2 hchk0 ⟨by omega, h1, h2⟩
      · simp only [ha, ↓reduceIte, Fin.reduceEq, Nat.zero_add] at h0 h1 h2
        exact ih d0 (d1 - c1 e) d2 hchk1 ⟨h0, by omega, h2⟩
      · simp only [ha, ↓reduceIte, Fin.reduceEq, Nat.zero_add] at h0 h1 h2
        exact ih d0 d1 (d2 - c2 e) hchk2 ⟨h0, h1, by omega⟩

theorem no_three_way_cover_ge_bb {m : ℕ} (L : List (Fin m)) (hnd : L.Nodup) (hmem : ∀ e : Fin m, e ∈ L)
    {c0 c1 c2 : Fin m → ℕ} {t0 t1 t2 : ℕ}
    (htest : noCoverGe3Go (prepGe3 (L.map fun e => (c0 e, c1 e, c2 e))) t0 t1 t2 = true)
    (A : Allocation 3 m) :
    ¬ (t0 ≤ bundleSumNat c0 (bundle A 0) ∧
       t1 ≤ bundleSumNat c1 (bundle A 1) ∧
       t2 ≤ bundleSumNat c2 (bundle A 2)) := by
  rintro ⟨h0, h1, h2⟩
  rw [← list_sum_eq_bundleSumNat L hnd hmem c0 A 0] at h0
  rw [← list_sum_eq_bundleSumNat L hnd hmem c1 A 1] at h1
  rw [← list_sum_eq_bundleSumNat L hnd hmem c2 A 2] at h2
  exact noCoverGe3Go_sound L c0 c1 c2 A t0 t1 t2 htest ⟨h0, h1, h2⟩

def sums4 : List (ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ × ℕ
  | [] => (0, 0, 0, 0, 0)
  | (a, b, c, d) :: xs =>
    let (s, s0, s1, s2, s3) := sums4 xs
    (max4 a b c d + s, a + s0, b + s1, c + s2, d + s3)

def prepGe4 : List (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
  | [] => []
  | (a, b, c, d) :: xs =>
    let (s, s0, s1, s2, s3) := sums4 xs
    (a, b, c, d, max4 a b c d + s, a + s0, b + s1, c + s2, d + s3) :: prepGe4 xs

def noCoverGe4Go : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Bool
  | [], d0, d1, d2, d3 => !(d0 == 0 && d1 == 0 && d2 == 0 && d3 == 0)
  | (a, b, c, d, s, s0, s1, s2, s3) :: xs, d0, d1, d2, d3 =>
    if s0 < d0 || s1 < d1 || s2 < d2 || s3 < d3 || s < d0 + d1 + d2 + d3 then true
    else
      noCoverGe4Go xs (d0 - a) d1 d2 d3 &&
      noCoverGe4Go xs d0 (d1 - b) d2 d3 &&
      noCoverGe4Go xs d0 d1 (d2 - c) d3 &&
      noCoverGe4Go xs d0 d1 d2 (d3 - d)

private theorem sums4_ge {m : ℕ} (L : List (Fin m)) (c0 c1 c2 c3 : Fin m → ℕ) (A : Allocation 4 m) :
    let (s, s0, s1, s2, s3) := sums4 (L.map fun e => (c0 e, c1 e, c2 e, c3 e))
    (L.map fun e => if A e = 0 then c0 e else 0).sum ≤ s0 ∧
    (L.map fun e => if A e = 1 then c1 e else 0).sum ≤ s1 ∧
    (L.map fun e => if A e = 2 then c2 e else 0).sum ≤ s2 ∧
    (L.map fun e => if A e = 3 then c3 e else 0).sum ≤ s3 ∧
    (L.map fun e => if A e = 0 then c0 e else 0).sum +
    (L.map fun e => if A e = 1 then c1 e else 0).sum +
    (L.map fun e => if A e = 2 then c2 e else 0).sum +
    (L.map fun e => if A e = 3 then c3 e else 0).sum ≤ s := by
  induction L with
  | nil => simp [sums4]
  | cons e es ih =>
    simp only [List.map_cons, sums4, List.sum_cons]
    rcases hss : sums4 (es.map fun e => (c0 e, c1 e, c2 e, c3 e)) with ⟨s, s0, s1, s2, s3⟩
    rw [hss] at ih
    dsimp only at ih
    rcases ih with ⟨ih0, ih1, ih2, ih3, ihsum⟩
    rcases fin4_cases (A e) with ha | ha | ha | ha <;>
      simp only [ha, ↓reduceIte, Fin.reduceEq, Nat.zero_add, max4] <;>
      omega

private theorem noCoverGe4Go_sound {m : ℕ} (L : List (Fin m)) (c0 c1 c2 c3 : Fin m → ℕ)
    (A : Allocation 4 m) :
    ∀ d0 d1 d2 d3,
      noCoverGe4Go (prepGe4 (L.map fun e => (c0 e, c1 e, c2 e, c3 e))) d0 d1 d2 d3 = true →
      ¬ (d0 ≤ (L.map fun e => if A e = 0 then c0 e else 0).sum ∧
         d1 ≤ (L.map fun e => if A e = 1 then c1 e else 0).sum ∧
         d2 ≤ (L.map fun e => if A e = 2 then c2 e else 0).sum ∧
         d3 ≤ (L.map fun e => if A e = 3 then c3 e else 0).sum) := by
  induction L with
  | nil =>
    intro d0 d1 d2 d3 hchk ⟨h0, h1, h2, h3⟩
    simp only [List.map_nil, List.sum_nil] at h0 h1 h2 h3
    obtain ⟨rfl, rfl, rfl, rfl⟩ : d0 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ d3 = 0 :=
      ⟨by omega, by omega, by omega, by omega⟩
    simp [prepGe4, noCoverGe4Go] at hchk
  | cons e es ih =>
    intro d0 d1 d2 d3 hchk ⟨h0, h1, h2, h3⟩
    simp only [List.map_cons, prepGe4, noCoverGe4Go, List.sum_cons] at hchk h0 h1 h2 h3
    rcases hss : sums4 (es.map fun e => (c0 e, c1 e, c2 e, c3 e)) with ⟨s, s0, s1, s2, s3⟩
    rw [hss] at hchk
    dsimp only at hchk
    split_ifs at hchk with hlt
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hlt
      have hge := sums4_ge (e :: es) c0 c1 c2 c3 A
      simp only [List.map_cons, sums4, List.sum_cons] at hge
      rw [hss] at hge
      dsimp only at hge
      omega
    · simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨hchk0, hchk1⟩, hchk2⟩, hchk3⟩
      rcases fin4_cases (A e) with ha | ha | ha | ha
      · simp only [ha, ↓reduceIte, Fin.reduceEq, Nat.zero_add] at h0 h1 h2 h3
        exact ih (d0 - c0 e) d1 d2 d3 hchk0 ⟨by omega, h1, h2, h3⟩
      · simp only [ha, ↓reduceIte, Fin.reduceEq, Nat.zero_add] at h0 h1 h2 h3
        exact ih d0 (d1 - c1 e) d2 d3 hchk1 ⟨h0, by omega, h2, h3⟩
      · simp only [ha, ↓reduceIte, Fin.reduceEq, Nat.zero_add] at h0 h1 h2 h3
        exact ih d0 d1 (d2 - c2 e) d3 hchk2 ⟨h0, h1, by omega, h3⟩
      · simp only [ha, ↓reduceIte, Fin.reduceEq, Nat.zero_add] at h0 h1 h2 h3
        exact ih d0 d1 d2 (d3 - c3 e) hchk3 ⟨h0, h1, h2, by omega⟩

theorem no_four_way_cover_ge_bb {m : ℕ} (L : List (Fin m)) (hnd : L.Nodup) (hmem : ∀ e : Fin m, e ∈ L)
    {c0 c1 c2 c3 : Fin m → ℕ} {t0 t1 t2 t3 : ℕ}
    (htest : noCoverGe4Go (prepGe4 (L.map fun e => (c0 e, c1 e, c2 e, c3 e))) t0 t1 t2 t3 = true)
    (A : Allocation 4 m) :
    ¬ (t0 ≤ bundleSumNat c0 (bundle A 0) ∧
       t1 ≤ bundleSumNat c1 (bundle A 1) ∧
       t2 ≤ bundleSumNat c2 (bundle A 2) ∧
       t3 ≤ bundleSumNat c3 (bundle A 3)) := by
  rintro ⟨h0, h1, h2, h3⟩
  rw [← list_sum_eq_bundleSumNat L hnd hmem c0 A 0] at h0
  rw [← list_sum_eq_bundleSumNat L hnd hmem c1 A 1] at h1
  rw [← list_sum_eq_bundleSumNat L hnd hmem c2 A 2] at h2
  rw [← list_sum_eq_bundleSumNat L hnd hmem c3 A 3] at h3
  exact noCoverGe4Go_sound L c0 c1 c2 c3 A t0 t1 t2 t3 htest ⟨h0, h1, h2, h3⟩

end CompMMS.LowerCerts



/-! ### Concrete Lower-Bound Profiles and `4/1677` Separation -/

namespace CompMMS.LowerCerts

open CompMMS

def chore3Base : Fin 3 → Fin 9 → ℕ :=
  ![ ![6, 15, 22, 26, 10, 7, 12, 19, 12],
     ![6, 15, 23, 26, 10, 8, 11, 18, 12],
     ![6, 16, 22, 27, 10, 7, 11, 18, 12] ]

def good3Base : Fin 3 → Fin 9 → ℕ :=
  ![ ![1, 16, 23, 26, 4, 10, 12, 19, 9],
     ![1, 16, 22, 26, 4, 9, 13, 20, 9],
     ![1, 15, 23, 25, 4, 10, 13, 20, 9] ]

def chore4RowA : Fin 11 → ℕ := ![19, 40, 31, 37, 16, 37, 25, 40, 25, 31, 59]
def chore4RowB : Fin 11 → ℕ := ![7, 15, 9, 13, 5, 13, 8, 15, 8, 9, 18]
def chore4Base : Fin 4 → Fin 11 → ℕ := ![chore4RowA, chore4RowA, chore4RowB, chore4RowB]

def good4RowG : Fin 11 → ℕ := ![1, 17, 3, 10, 1, 10, 7, 7, 7, 3, 18]
def good4RowH : Fin 11 → ℕ := ![1, 14, 5, 10, 1, 9, 6, 7, 7, 5, 19]
def good4Base : Fin 4 → Fin 11 → ℕ := ![good4RowG, good4RowG, good4RowH, good4RowH]

def editRow {n m : ℕ} (J : Fin n → Fin m → ℕ) (ag : Fin n) (it : Fin m)
    (delta : ℤ) : Fin n → Fin m → ℕ :=
  fun i e => if i = ag ∧ e = it then ((J i e : ℤ) + delta).toNat else J i e

def chore3J1 := editRow chore3Base 0 1 1
def chore3J2 := editRow chore3Base 1 0 1

def good3J1 := editRow good3Base 0 1 (-1)
def good3J2 := editRow good3Base 1 0 (-1)

def chore4J1 := editRow chore4Base 3 6 1
def chore4J2 := editRow chore4Base 2 6 1

def good4J1 := editRow good4Base 2 1 (-1)
def good4J2 := editRow good4Base 3 1 (-1)

-- Personal MMS partitions (3x3 grid and 4-agent templates)
def part3Rows : Allocation 3 9 := ![0,0,0,1,1,1,2,2,2]
def part3Cols : Allocation 3 9 := ![0,1,2,0,1,2,0,1,2]
def part3U    : Allocation 3 9 := ![2,0,1,0,1,2,1,2,2]
def part3Personal : Fin 3 → Allocation 3 9 := ![part3Rows, part3Cols, part3U]

def part4TypeA : Allocation 4 11 := ![0,0,0,1,1,1,2,2,2,3,3]
def part4TypeB : Allocation 4 11 := ![1,2,3,0,1,3,0,2,3,0,1]
def part4Personal : Fin 4 → Allocation 4 11 := ![part4TypeA, part4TypeA, part4TypeB, part4TypeB]

-- Exact-MMS witnesses for J1 and J2
def chore3W1 : Allocation 3 9 := ![0,1,2,1,2,0,2,0,0]
def chore3W2 : Allocation 3 9 := ![2,1,0,2,2,0,1,1,0]
def good3W1  : Allocation 3 9 := ![0,1,2,1,2,0,2,0,0]
def good3W2  : Allocation 3 9 := ![0,0,2,1,0,0,1,2,0]
def chore4W1 : Allocation 4 11 := ![2,1,2,3,0,2,1,0,1,0,3]
def chore4W2 : Allocation 4 11 := ![3,1,3,3,0,2,1,0,1,0,2]
def good4W1  : Allocation 4 11 := ![2,1,3,3,0,0,3,1,0,0,2]
def good4W2  : Allocation 4 11 := ![3,1,2,2,0,0,2,1,0,0,3]

private theorem bundleSumNat_toReal_eq {n m : ℕ} (J : Fin n → Fin m → ℕ)
    (i : Fin n) (A : Allocation n m) (j : Fin n) :
    bundleValue (toReal J) i A j = (bundleSumNat (J i) (bundle A j) : ℝ) := by
  dsimp only [bundleValue, toReal]
  exact bundleSum_toReal (J i) (bundle A j)

private theorem mms_of_equipartition_nat {n m : ℕ} [NeZero n] (J : Fin n → Fin m → ℕ)
    (P : Fin n → Allocation n m) (u : Fin n → ℕ)
    (h : ∀ i j, bundleSumNat (J i) (bundle (P i) j) = u i) :
    ∀ i, goodsMMS (toReal J) i = u i ∧ choresMMS (toReal J) i = u i := by
  intro i
  apply equipartition_mms (toReal J) i (P i) (u i)
  intro j
  rw [bundleSumNat_toReal_eq, h i j]

private theorem edited_chore_mms {n m : ℕ} [NeZero n]
    (J : Fin n → Fin m → ℕ) (P : Fin n → Allocation n m)
    (u : Fin n → ℕ) (h : ∀ i j, bundleSumNat (J i) (bundle (P i) j) = u i)
    (i : Fin n) (e0 : Fin m) :
    choresMMS (toReal (editRow J i e0 1)) i = (u i + 1 : ℕ) := by
  let J' := editRow J i e0 1
  have hrow : ∀ e, J' i e = J i e + if e = e0 then 1 else 0 := by
    intro e
    simp only [J', editRow, true_and]
    split_ifs with he
    · subst he; omega
    · omega
  have htot_J : ∑ e : Fin m, J i e = n * u i := by
    rw [← sum_bundles (J i) (P i)]
    calc ∑ j : Fin n, ∑ e ∈ bundle (P i) j, J i e
        = ∑ j : Fin n, u i := Finset.sum_congr rfl fun j _ => h i j
      _ = n * u i := by simp
  have htot_J' : ∑ e : Fin m, J' i e = n * u i + 1 := by
    simp_rw [hrow, Finset.sum_add_distrib]
    simp [htot_J]
  have hP_le : ∀ j, bundleSumNat (J' i) (bundle (P i) j) ≤ u i + 1 := by
    intro j
    unfold bundleSumNat
    simp_rw [hrow, Finset.sum_add_distrib]
    have h1 : ∑ e ∈ bundle (P i) j, J i e = u i := h i j
    have h2 : (∑ e ∈ bundle (P i) j, if e = e0 then 1 else 0) ≤ 1 := by
      simp only [Finset.sum_ite_eq']
      split_ifs <;> omega
    omega
  apply le_antisymm
  · refine (choresMMS_le_max (toReal J') i (P i)).trans ?_
    refine ciSup_le fun j => ?_
    rw [bundleSumNat_toReal_eq]
    exact_mod_cast hP_le j
  · refine le_ciInf fun Q => ?_
    have hsumQ : ∑ j : Fin n, bundleSumNat (J' i) (bundle Q j) = n * u i + 1 := by
      unfold bundleSumNat
      rw [sum_bundles (J' i) Q, htot_J']
    have hex : ∃ j : Fin n, u i + 1 ≤ bundleSumNat (J' i) (bundle Q j) := by
      by_contra! hlt
      have hsum_le : ∑ j : Fin n, bundleSumNat (J' i) (bundle Q j) ≤ ∑ _j : Fin n, u i :=
        Finset.sum_le_sum fun j _ => Nat.le_of_lt_succ (hlt j)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_le
      omega
    obtain ⟨j, hj⟩ := hex
    refine le_trans ?_ (le_ciSup (f := fun j => bundleValue (toReal J') i Q j)
      (Finite.bddAbove_range _) j)
    rw [bundleSumNat_toReal_eq]
    exact_mod_cast hj

private theorem edited_good_mms {n m : ℕ} [NeZero n]
    (J : Fin n → Fin m → ℕ) (P : Fin n → Allocation n m)
    (u : Fin n → ℕ) (h : ∀ i j, bundleSumNat (J i) (bundle (P i) j) = u i)
    (i : Fin n) (e0 : Fin m) (he0 : 1 ≤ J i e0) (hu : 1 ≤ u i) :
    goodsMMS (toReal (editRow J i e0 (-1))) i = ((u i - 1 : ℕ) : ℝ) := by
  let J' := editRow J i e0 (-1)
  have hrow : ∀ e, J' i e + (if e = e0 then 1 else 0) = J i e := by
    intro e
    simp only [J', editRow, true_and]
    split_ifs with h1
    · subst h1; omega
    · omega
  have htot_J : ∑ e : Fin m, J i e = n * u i := by
    rw [← sum_bundles (J i) (P i)]
    calc ∑ j : Fin n, ∑ e ∈ bundle (P i) j, J i e
        = ∑ j : Fin n, u i := Finset.sum_congr rfl fun j _ => h i j
      _ = n * u i := by simp
  have htot_J' : ∑ e : Fin m, J' i e + 1 = n * u i := by
    have := Finset.sum_congr rfl (fun e (_ : e ∈ Finset.univ) => hrow e)
    rw [Finset.sum_add_distrib] at this
    simpa [htot_J] using this
  have hP_ge : ∀ j, u i - 1 ≤ bundleSumNat (J' i) (bundle (P i) j) := by
    intro j
    unfold bundleSumNat
    have hsum := Finset.sum_congr rfl (fun e (_ : e ∈ bundle (P i) j) => hrow e)
    rw [Finset.sum_add_distrib] at hsum
    have h1 : ∑ e ∈ bundle (P i) j, J i e = u i := h i j
    have h2 : (∑ e ∈ bundle (P i) j, if e = e0 then 1 else 0) ≤ 1 := by
      simp only [Finset.sum_ite_eq']
      split_ifs <;> omega
    have heq : (∑ e ∈ bundle (P i) j, J' i e) +
        (∑ e ∈ bundle (P i) j, if e = e0 then 1 else 0) = u i := hsum.trans h1
    omega
  apply le_antisymm
  · refine ciSup_le fun Q => ?_
    have hsumQ : ∑ j : Fin n, bundleSumNat (J' i) (bundle Q j) + 1 = n * u i := by
      unfold bundleSumNat
      rw [sum_bundles (J' i) Q, htot_J']
    have hex : ∃ j : Fin n, bundleSumNat (J' i) (bundle Q j) ≤ u i - 1 := by
      by_contra! hgt
      have hsum_ge : ∑ _j : Fin n, u i ≤ ∑ j : Fin n, bundleSumNat (J' i) (bundle Q j) :=
        Finset.sum_le_sum fun j _ => by have := hgt j; omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_ge
      omega
    obtain ⟨j, hj⟩ := hex
    refine (ciInf_le (Finite.bddBelow_range _) j).trans ?_
    rw [bundleSumNat_toReal_eq]
    exact_mod_cast hj
  · refine le_trans ?_ (min_le_goodsMMS (toReal J') i (P i))
    refine le_ciInf fun j => ?_
    rw [bundleSumNat_toReal_eq]
    exact_mod_cast hP_ge j

private theorem unedited_row_eq {n m : ℕ} (J : Fin n → Fin m → ℕ)
    (ag : Fin n) (it : Fin m) (d : ℤ) {i : Fin n} (hi : i ≠ ag) :
    editRow J ag it d i = J i := by
  ext e
  simp [editRow, hi]

private theorem editRow_singleUnitDiff {n m : ℕ} (J : Fin n → Fin m → ℕ)
    (a1 a2 : Fin n) (e1 e2 : Fin m) (d : ℤ) (hne : a1 ≠ a2) (hd : d.natAbs ≤ 1)
    (hge : ∀ i e, 0 ≤ (J i e : ℤ) + d) :
    SingleUnitDiff (editRow J a1 e1 d) (editRow J a2 e2 d) := by
  intro i
  by_cases hi1 : i = a1
  · subst hi1
    refine ⟨e1, fun e he => by simp [editRow, hne, he], ?_⟩
    simp only [editRow, hne, and_self, ↓reduceIte, false_and]
    have hnonneg := hge i e1
    omega
  · by_cases hi2 : i = a2
    · subst hi2
      refine ⟨e2, fun e he => by simp [editRow, Ne.symm hne, he], ?_⟩
      simp only [editRow, Ne.symm hne, and_self, ↓reduceIte, false_and]
      have hnonneg := hge i e2
      omega
    · refine ⟨e1, fun e _ => by simp [editRow, hi1, hi2], ?_⟩
      simp [editRow, hi1, hi2]

private theorem choresMMS_row_eq {n m : ℕ} [NeZero n] {u v : Fin n → Fin m → ℕ}
    {i : Fin n} (h : u i = v i) : choresMMS (toReal u) i = choresMMS (toReal v) i := by
  simp only [choresMMS, bundleValue, toReal, bundleSum, h]

private theorem goodsMMS_row_eq {n m : ℕ} [NeZero n] {u v : Fin n → Fin m → ℕ}
    {i : Fin n} (h : u i = v i) : goodsMMS (toReal u) i = goodsMMS (toReal v) i := by
  simp only [goodsMMS, bundleValue, toReal, bundleSum, h]

private theorem chore3_base_eq :
    ∀ i j : Fin 3, bundleSumNat (chore3Base i) (bundle (part3Personal i) j) = 43 := by decide
private theorem good3_base_eq :
    ∀ i j : Fin 3, bundleSumNat (good3Base i) (bundle (part3Personal i) j) = 40 := by decide
private theorem chore4_base_eq :
    ∀ i j : Fin 4, bundleSumNat (chore4Base i) (bundle (part4Personal i) j) = ![90, 90, 30, 30] i := by decide
private theorem good4_base_eq :
    ∀ i j : Fin 4, bundleSumNat (good4Base i) (bundle (part4Personal i) j) = 21 := by decide

private theorem chore3_witnesses :
    (∀ i : Fin 3, bundleSumNat (chore3J1 i) (bundle chore3W1 i) ≤ ![44, 43, 43] i) ∧
    (∀ i : Fin 3, bundleSumNat (chore3J2 i) (bundle chore3W2 i) ≤ ![43, 44, 43] i) := by decide
private theorem good3_witnesses :
    (∀ i : Fin 3, ![39, 40, 40] i ≤ bundleSumNat (good3J1 i) (bundle good3W1 i)) ∧
    (∀ i : Fin 3, ![40, 39, 40] i ≤ bundleSumNat (good3J2 i) (bundle good3W2 i)) := by decide
private theorem chore4_witnesses :
    (∀ i : Fin 4, bundleSumNat (chore4J1 i) (bundle chore4W1 i) ≤ ![90, 90, 30, 31] i) ∧
    (∀ i : Fin 4, bundleSumNat (chore4J2 i) (bundle chore4W2 i) ≤ ![90, 90, 31, 30] i) := by decide
private theorem good4_witnesses :
    (∀ i : Fin 4, ![21, 21, 20, 21] i ≤ bundleSumNat (good4J1 i) (bundle good4W1 i)) ∧
    (∀ i : Fin 4, ![21, 21, 21, 20] i ≤ bundleSumNat (good4J2 i) (bundle good4W2 i)) := by decide

def ordC3 : List (Fin 9) := [3, 2, 7, 1, 8, 6, 4, 5, 0]
def ordG3 : List (Fin 9) := [3, 2, 7, 1, 6, 5, 8, 4, 0]
def ordC4 : List (Fin 11) := [10, 1, 7, 3, 5, 2, 9, 6, 8, 0, 4]
def ordG4 : List (Fin 11) := [10, 1, 3, 5, 6, 7, 8, 2, 9, 0, 4]

private theorem ordC3_ok : ordC3.Nodup ∧ ∀ e : Fin 9, e ∈ ordC3 := by decide
private theorem ordG3_ok : ordG3.Nodup ∧ ∀ e : Fin 9, e ∈ ordG3 := by decide
private theorem ordC4_ok : ordC4.Nodup ∧ ∀ e : Fin 11, e ∈ ordC4 := by decide
private theorem ordG4_ok : ordG4.Nodup ∧ ∀ e : Fin 11, e ∈ ordG4 := by decide

private theorem chore3_base_no_cover :
    noCoverLe3Go (prepLe3 (ordC3.map fun e => (chore3Base 0 e, chore3Base 1 e, chore3Base 2 e)))
      43 43 43 = true := by decide

private theorem good3_base_no_cover :
    noCoverGe3Go (prepGe3 (ordG3.map fun e => (good3Base 0 e, good3Base 1 e, good3Base 2 e)))
      40 40 40 = true := by decide

private theorem chore4_base_no_cover :
    noCoverLe4Go (prepLe4 (ordC4.map fun e =>
      (chore4Base 0 e, chore4Base 1 e, chore4Base 2 e, chore4Base 3 e)))
      92 92 30 30 = true := by decide

private theorem good4_base_no_cover :
    noCoverGe4Go (prepGe4 (ordG4.map fun e =>
      (good4RowG e, good4RowG e, good4RowH e, good4RowH e)))
      21 21 21 21 = true := by decide

def R_chore3 : Ranking 3 9 := inducesRanking (toReal (refinedP chore3J1 chore3J2))
def R_good3  : Ranking 3 9 := inducesRanking (toReal (refinedP good3J1 good3J2))
def R_chore4_v2 : Ranking 4 11 := inducesRanking (toReal (refinedP chore4J1 chore4J2))
def R_good4  : Ranking 4 11 := inducesRanking (toReal (refinedP good4J1 good4J2))

private theorem chore3J1_mms (i : Fin 3) : choresMMS (toReal chore3J1) i = ![44, 43, 43] i := by
  rcases fin3_cases i with rfl | rfl | rfl
  · exact edited_chore_mms chore3Base part3Personal (fun _ => 43) chore3_base_eq 0 1
  · have h : chore3J1 1 = chore3Base 1 := unedited_row_eq chore3Base 0 1 1 (by decide)
    rw [choresMMS_row_eq h]
    exact (mms_of_equipartition_nat chore3Base part3Personal (fun _ => 43) chore3_base_eq 1).2
  · have h : chore3J1 2 = chore3Base 2 := unedited_row_eq chore3Base 0 1 1 (by decide)
    rw [choresMMS_row_eq h]
    exact (mms_of_equipartition_nat chore3Base part3Personal (fun _ => 43) chore3_base_eq 2).2

private theorem chore3J2_mms (i : Fin 3) : choresMMS (toReal chore3J2) i = ![43, 44, 43] i := by
  rcases fin3_cases i with rfl | rfl | rfl
  · have h : chore3J2 0 = chore3Base 0 := unedited_row_eq chore3Base 1 0 1 (by decide)
    rw [choresMMS_row_eq h]
    exact (mms_of_equipartition_nat chore3Base part3Personal (fun _ => 43) chore3_base_eq 0).2
  · exact edited_chore_mms chore3Base part3Personal (fun _ => 43) chore3_base_eq 1 0
  · have h : chore3J2 2 = chore3Base 2 := unedited_row_eq chore3Base 1 0 1 (by decide)
    rw [choresMMS_row_eq h]
    exact (mms_of_equipartition_nat chore3Base part3Personal (fun _ => 43) chore3_base_eq 2).2

theorem three_chores_lower :
    ClassChoresDistortionAtLeast R_chore3 (44 / 43 : ℝ) := by
  refine limit_lower_bound_chores chore3J1 chore3J2
    (editRow_singleUnitDiff chore3Base 0 1 1 0 1 (by decide) (by decide) (fun _ _ => by positivity))
    (44 / 43) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · intro i; rw [chore3J1_mms]; rcases fin3_cases i with rfl | rfl | rfl <;> norm_num
  · intro i; rw [chore3J2_mms]; rcases fin3_cases i with rfl | rfl | rfl <;> norm_num
  · refine ⟨chore3W1, fun i => ?_⟩
    rw [one_mul, bundleSumNat_toReal_eq, chore3J1_mms]
    have hw := chore3_witnesses.1 i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp at hw ⊢ <;> exact_mod_cast hw
  · refine ⟨chore3W2, fun i => ?_⟩
    rw [one_mul, bundleSumNat_toReal_eq, chore3J2_mms]
    have hw := chore3_witnesses.2 i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp at hw ⊢ <;> exact_mod_cast hw
  · intro A
    by_contra! hlt
    apply no_three_way_cover_bb ordC3 ordC3_ok.1 ordC3_ok.2 chore3_base_no_cover A
    have h0 : bundleSumNat (chore3Base 0) (bundle A 0) ≤ 43 := by
      have h := hlt.2 0; rw [chore3J2_mms, bundleSumNat_toReal_eq,
        show chore3J2 0 = chore3Base 0 from unedited_row_eq chore3Base 1 0 1 (by decide)] at h
      dsimp at h
      have hnat : (bundleSumNat (chore3Base 0) (bundle A 0) : ℝ) < 44 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hnat)
    have h1 : bundleSumNat (chore3Base 1) (bundle A 1) ≤ 43 := by
      have h := hlt.1 1; rw [chore3J1_mms, bundleSumNat_toReal_eq,
        show chore3J1 1 = chore3Base 1 from unedited_row_eq chore3Base 0 1 1 (by decide)] at h
      dsimp at h
      have hnat : (bundleSumNat (chore3Base 1) (bundle A 1) : ℝ) < 44 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hnat)
    have h2 : bundleSumNat (chore3Base 2) (bundle A 2) ≤ 43 := by
      have h := hlt.1 2; rw [chore3J1_mms, bundleSumNat_toReal_eq,
        show chore3J1 2 = chore3Base 2 from unedited_row_eq chore3Base 0 1 1 (by decide)] at h
      dsimp at h
      have hnat : (bundleSumNat (chore3Base 2) (bundle A 2) : ℝ) < 44 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hnat)
    exact ⟨h0, h1, h2⟩

private theorem good3J1_mms (i : Fin 3) : goodsMMS (toReal good3J1) i = ![39, 40, 40] i := by
  rcases fin3_cases i with rfl | rfl | rfl
  · exact edited_good_mms good3Base part3Personal (fun _ => 40) good3_base_eq 0 1 (by decide) (by decide)
  · have h : good3J1 1 = good3Base 1 := unedited_row_eq good3Base 0 1 (-1) (by decide)
    rw [goodsMMS_row_eq h]
    exact (mms_of_equipartition_nat good3Base part3Personal (fun _ => 40) good3_base_eq 1).1
  · have h : good3J1 2 = good3Base 2 := unedited_row_eq good3Base 0 1 (-1) (by decide)
    rw [goodsMMS_row_eq h]
    exact (mms_of_equipartition_nat good3Base part3Personal (fun _ => 40) good3_base_eq 2).1

private theorem good3J2_mms (i : Fin 3) : goodsMMS (toReal good3J2) i = ![40, 39, 40] i := by
  rcases fin3_cases i with rfl | rfl | rfl
  · have h : good3J2 0 = good3Base 0 := unedited_row_eq good3Base 1 0 (-1) (by decide)
    rw [goodsMMS_row_eq h]
    exact (mms_of_equipartition_nat good3Base part3Personal (fun _ => 40) good3_base_eq 0).1
  · exact edited_good_mms good3Base part3Personal (fun _ => 40) good3_base_eq 1 0 (by decide) (by decide)
  · have h : good3J2 2 = good3Base 2 := unedited_row_eq good3Base 1 0 (-1) (by decide)
    rw [goodsMMS_row_eq h]
    exact (mms_of_equipartition_nat good3Base part3Personal (fun _ => 40) good3_base_eq 2).1

theorem three_goods_lower :
    ClassGoodsDistortionAtLeast R_good3 (40 / 39 : ℝ) := by
  refine limit_lower_bound_goods good3J1 good3J2
    (editRow_singleUnitDiff good3Base 0 1 1 0 (-1) (by decide) (by decide) (by decide))
    (40 / 39) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · intro i; rw [good3J1_mms]; rcases fin3_cases i with rfl | rfl | rfl <;> norm_num
  · intro i; rw [good3J2_mms]; rcases fin3_cases i with rfl | rfl | rfl <;> norm_num
  · refine ⟨good3W1, fun i => ?_⟩
    rw [one_mul, bundleSumNat_toReal_eq, good3J1_mms]
    have hw := good3_witnesses.1 i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp at hw ⊢ <;> exact_mod_cast hw
  · refine ⟨good3W2, fun i => ?_⟩
    rw [one_mul, bundleSumNat_toReal_eq, good3J2_mms]
    have hw := good3_witnesses.2 i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp at hw ⊢ <;> exact_mod_cast hw
  · intro A
    by_contra! hgt
    apply no_three_way_cover_ge_bb ordG3 ordG3_ok.1 ordG3_ok.2 good3_base_no_cover A
    have h0 : 40 ≤ bundleSumNat (good3Base 0) (bundle A 0) := by
      have h := hgt.2 0; rw [good3J2_mms, bundleSumNat_toReal_eq,
        show good3J2 0 = good3Base 0 from unedited_row_eq good3Base 1 0 (-1) (by decide)] at h
      dsimp at h
      have hnat : (39 : ℝ) < bundleSumNat (good3Base 0) (bundle A 0) := by linarith
      exact Nat.succ_le_of_lt (by exact_mod_cast hnat)
    have h1 : 40 ≤ bundleSumNat (good3Base 1) (bundle A 1) := by
      have h := hgt.1 1; rw [good3J1_mms, bundleSumNat_toReal_eq,
        show good3J1 1 = good3Base 1 from unedited_row_eq good3Base 0 1 (-1) (by decide)] at h
      dsimp at h
      have hnat : (39 : ℝ) < bundleSumNat (good3Base 1) (bundle A 1) := by linarith
      exact Nat.succ_le_of_lt (by exact_mod_cast hnat)
    have h2 : 40 ≤ bundleSumNat (good3Base 2) (bundle A 2) := by
      have h := hgt.1 2; rw [good3J1_mms, bundleSumNat_toReal_eq,
        show good3J1 2 = good3Base 2 from unedited_row_eq good3Base 0 1 (-1) (by decide)] at h
      dsimp at h
      have hnat : (39 : ℝ) < bundleSumNat (good3Base 2) (bundle A 2) := by linarith
      exact Nat.succ_le_of_lt (by exact_mod_cast hnat)
    exact ⟨h0, h1, h2⟩

theorem goods_chores_separation_3_9 :
    (40 / 39 : ℝ) - (44 / 43 : ℝ) = 4 / 1677 := by
  norm_num

private theorem chore4J1_mms (i : Fin 4) : choresMMS (toReal chore4J1) i = ![90, 90, 30, 31] i := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · have h : chore4J1 0 = chore4Base 0 := unedited_row_eq chore4Base 3 6 1 (by decide)
    rw [choresMMS_row_eq h]
    exact (mms_of_equipartition_nat chore4Base part4Personal ![90, 90, 30, 30] chore4_base_eq 0).2
  · have h : chore4J1 1 = chore4Base 1 := unedited_row_eq chore4Base 3 6 1 (by decide)
    rw [choresMMS_row_eq h]
    exact (mms_of_equipartition_nat chore4Base part4Personal ![90, 90, 30, 30] chore4_base_eq 1).2
  · have h : chore4J1 2 = chore4Base 2 := unedited_row_eq chore4Base 3 6 1 (by decide)
    rw [choresMMS_row_eq h]
    exact (mms_of_equipartition_nat chore4Base part4Personal ![90, 90, 30, 30] chore4_base_eq 2).2
  · exact edited_chore_mms chore4Base part4Personal ![90, 90, 30, 30] chore4_base_eq 3 6

private theorem chore4J2_mms (i : Fin 4) : choresMMS (toReal chore4J2) i = ![90, 90, 31, 30] i := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · have h : chore4J2 0 = chore4Base 0 := unedited_row_eq chore4Base 2 6 1 (by decide)
    rw [choresMMS_row_eq h]
    exact (mms_of_equipartition_nat chore4Base part4Personal ![90, 90, 30, 30] chore4_base_eq 0).2
  · have h : chore4J2 1 = chore4Base 1 := unedited_row_eq chore4Base 2 6 1 (by decide)
    rw [choresMMS_row_eq h]
    exact (mms_of_equipartition_nat chore4Base part4Personal ![90, 90, 30, 30] chore4_base_eq 1).2
  · exact edited_chore_mms chore4Base part4Personal ![90, 90, 30, 30] chore4_base_eq 2 6
  · have h : chore4J2 3 = chore4Base 3 := unedited_row_eq chore4Base 2 6 1 (by decide)
    rw [choresMMS_row_eq h]
    exact (mms_of_equipartition_nat chore4Base part4Personal ![90, 90, 30, 30] chore4_base_eq 3).2

theorem four_chores_v2_lower :
    ClassChoresDistortionAtLeast R_chore4_v2 (31 / 30 : ℝ) := by
  refine limit_lower_bound_chores chore4J1 chore4J2
    (editRow_singleUnitDiff chore4Base 3 2 6 6 1 (by decide) (by decide) (fun _ _ => by positivity))
    (31 / 30) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · intro i; rw [chore4J1_mms]; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> norm_num
  · intro i; rw [chore4J2_mms]; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> norm_num
  · refine ⟨chore4W1, fun i => ?_⟩
    rw [one_mul, bundleSumNat_toReal_eq, chore4J1_mms]
    have hw := chore4_witnesses.1 i
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp at hw ⊢ <;> exact_mod_cast hw
  · refine ⟨chore4W2, fun i => ?_⟩
    rw [one_mul, bundleSumNat_toReal_eq, chore4J2_mms]
    have hw := chore4_witnesses.2 i
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp at hw ⊢ <;> exact_mod_cast hw
  · intro A
    by_contra! hlt
    apply no_four_way_cover_bb ordC4 ordC4_ok.1 ordC4_ok.2 chore4_base_no_cover A
    have h0 : bundleSumNat (chore4Base 0) (bundle A 0) ≤ 92 := by
      have h := hlt.1 0; rw [chore4J1_mms, bundleSumNat_toReal_eq,
        show chore4J1 0 = chore4Base 0 from unedited_row_eq chore4Base 3 6 1 (by decide)] at h
      dsimp at h
      have hnat : (bundleSumNat (chore4Base 0) (bundle A 0) : ℝ) < 93 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hnat)
    have h1 : bundleSumNat (chore4Base 1) (bundle A 1) ≤ 92 := by
      have h := hlt.1 1; rw [chore4J1_mms, bundleSumNat_toReal_eq,
        show chore4J1 1 = chore4Base 1 from unedited_row_eq chore4Base 3 6 1 (by decide)] at h
      dsimp at h
      have hnat : (bundleSumNat (chore4Base 1) (bundle A 1) : ℝ) < 93 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hnat)
    have h2 : bundleSumNat (chore4Base 2) (bundle A 2) ≤ 30 := by
      have h := hlt.1 2; rw [chore4J1_mms, bundleSumNat_toReal_eq,
        show chore4J1 2 = chore4Base 2 from unedited_row_eq chore4Base 3 6 1 (by decide)] at h
      dsimp at h
      have hnat : (bundleSumNat (chore4Base 2) (bundle A 2) : ℝ) < 31 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hnat)
    have h3 : bundleSumNat (chore4Base 3) (bundle A 3) ≤ 30 := by
      have h := hlt.2 3; rw [chore4J2_mms, bundleSumNat_toReal_eq,
        show chore4J2 3 = chore4Base 3 from unedited_row_eq chore4Base 2 6 1 (by decide)] at h
      dsimp at h
      have hnat : (bundleSumNat (chore4Base 3) (bundle A 3) : ℝ) < 31 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hnat)
    exact ⟨h0, h1, h2, h3⟩

private theorem good4J1_mms (i : Fin 4) : goodsMMS (toReal good4J1) i = ![21, 21, 20, 21] i := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · have h : good4J1 0 = good4Base 0 := unedited_row_eq good4Base 2 1 (-1) (by decide)
    rw [goodsMMS_row_eq h]
    exact (mms_of_equipartition_nat good4Base part4Personal (fun _ => 21) good4_base_eq 0).1
  · have h : good4J1 1 = good4Base 1 := unedited_row_eq good4Base 2 1 (-1) (by decide)
    rw [goodsMMS_row_eq h]
    exact (mms_of_equipartition_nat good4Base part4Personal (fun _ => 21) good4_base_eq 1).1
  · exact edited_good_mms good4Base part4Personal (fun _ => 21) good4_base_eq 2 1 (by decide) (by decide)
  · have h : good4J1 3 = good4Base 3 := unedited_row_eq good4Base 2 1 (-1) (by decide)
    rw [goodsMMS_row_eq h]
    exact (mms_of_equipartition_nat good4Base part4Personal (fun _ => 21) good4_base_eq 3).1

private theorem good4J2_mms (i : Fin 4) : goodsMMS (toReal good4J2) i = ![21, 21, 21, 20] i := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · have h : good4J2 0 = good4Base 0 := unedited_row_eq good4Base 3 1 (-1) (by decide)
    rw [goodsMMS_row_eq h]
    exact (mms_of_equipartition_nat good4Base part4Personal (fun _ => 21) good4_base_eq 0).1
  · have h : good4J2 1 = good4Base 1 := unedited_row_eq good4Base 3 1 (-1) (by decide)
    rw [goodsMMS_row_eq h]
    exact (mms_of_equipartition_nat good4Base part4Personal (fun _ => 21) good4_base_eq 1).1
  · have h : good4J2 2 = good4Base 2 := unedited_row_eq good4Base 3 1 (-1) (by decide)
    rw [goodsMMS_row_eq h]
    exact (mms_of_equipartition_nat good4Base part4Personal (fun _ => 21) good4_base_eq 2).1
  · exact edited_good_mms good4Base part4Personal (fun _ => 21) good4_base_eq 3 1 (by decide) (by decide)

theorem four_goods_lower :
    ClassGoodsDistortionAtLeast R_good4 (21 / 20 : ℝ) := by
  refine limit_lower_bound_goods good4J1 good4J2
    (editRow_singleUnitDiff good4Base 2 3 1 1 (-1) (by decide) (by decide) (by decide))
    (21 / 20) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · intro i; rw [good4J1_mms]; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> norm_num
  · intro i; rw [good4J2_mms]; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> norm_num
  · refine ⟨good4W1, fun i => ?_⟩
    rw [one_mul, bundleSumNat_toReal_eq, good4J1_mms]
    have hw := good4_witnesses.1 i
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp at hw ⊢ <;> exact_mod_cast hw
  · refine ⟨good4W2, fun i => ?_⟩
    rw [one_mul, bundleSumNat_toReal_eq, good4J2_mms]
    have hw := good4_witnesses.2 i
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp at hw ⊢ <;> exact_mod_cast hw
  · intro A
    by_contra! hgt
    apply no_four_way_cover_ge_bb ordG4 ordG4_ok.1 ordG4_ok.2 good4_base_no_cover A
    have h0 : 21 ≤ bundleSumNat good4RowG (bundle A 0) := by
      have h := hgt.1 0; rw [good4J1_mms, bundleSumNat_toReal_eq,
        show good4J1 0 = good4RowG from unedited_row_eq good4Base 2 1 (-1) (by decide)] at h
      dsimp at h
      have hnat : (20 : ℝ) < bundleSumNat good4RowG (bundle A 0) := by linarith
      exact Nat.succ_le_of_lt (by exact_mod_cast hnat)
    have h1 : 21 ≤ bundleSumNat good4RowG (bundle A 1) := by
      have h := hgt.1 1; rw [good4J1_mms, bundleSumNat_toReal_eq,
        show good4J1 1 = good4RowG from unedited_row_eq good4Base 2 1 (-1) (by decide)] at h
      dsimp at h
      have hnat : (20 : ℝ) < bundleSumNat good4RowG (bundle A 1) := by linarith
      exact Nat.succ_le_of_lt (by exact_mod_cast hnat)
    have h2 : 21 ≤ bundleSumNat good4RowH (bundle A 2) := by
      have h := hgt.2 2; rw [good4J2_mms, bundleSumNat_toReal_eq,
        show good4J2 2 = good4RowH from unedited_row_eq good4Base 3 1 (-1) (by decide)] at h
      dsimp at h
      have hnat : (20 : ℝ) < bundleSumNat good4RowH (bundle A 2) := by linarith
      exact Nat.succ_le_of_lt (by exact_mod_cast hnat)
    have h3 : 21 ≤ bundleSumNat good4RowH (bundle A 3) := by
      have h := hgt.1 3; rw [good4J1_mms, bundleSumNat_toReal_eq,
        show good4J1 3 = good4RowH from unedited_row_eq good4Base 2 1 (-1) (by decide)] at h
      dsimp at h
      have hnat : (20 : ℝ) < bundleSumNat good4RowH (bundle A 3) := by linarith
      exact Nat.succ_le_of_lt (by exact_mod_cast hnat)
    exact ⟨h0, h1, h2, h3⟩

end CompMMS.LowerCerts

/-! ## Section 4: Exact `31/30` Distortion of the SODA v2 Four-Chore Ranking -/

namespace CompMMS.V2Class

open CompMMS CompMMS.LowerCerts

def P_v2 : Fin 4 → Fin 11 → ℕ := refinedP chore4J1 chore4J2

def v2FixedAlloc : Allocation 4 11 := ![1,1,1,0,2,3,3,0,2,3,2]
def v2Part0 : Allocation 4 11 := ![1,2,0,3,3,3,2,1,2,1,0]
def v2Part2 : Allocation 4 11 := ![0,2,3,3,0,1,3,2,1,1,0]

def finsetOfMask (m mask : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun e => mask.testBit e.val

private theorem binWeight_finsetOfMask {m mask : ℕ} (hm : mask < 2 ^ m) :
    binWeight (finsetOfMask m mask) = mask := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_binWeight]
  by_cases hk : k < m
  · apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp only [finsetOfMask, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨e, he, heq⟩ => heq ▸ he, fun h => ⟨⟨k, hk⟩, h, rfl⟩⟩
  · have hfalse : mask.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hfalse, decide_eq_false_iff_not, not_exists, not_and]
    intro e _ heq
    exact hk (heq ▸ e.isLt)

private theorem bundleSum_finsetOfMask {m mask : ℕ} (c : Fin m → ℕ) :
    bundleSumNat c (finsetOfMask m mask) = maskCost c mask := by
  unfold bundleSumNat maskCost finsetOfMask
  rw [← Finset.sum_filter]

private theorem v2_p0_masks :
    (∀ j : Fin 4, bundleSumNat (P_v2 0) (bundle v2Part0 j) ≤ maskCost (P_v2 0) 1028) ∧
    (∀ j : Fin 4, bundleSumNat (P_v2 1) (bundle v2Part0 j) ≤ maskCost (P_v2 1) 1028) ∧
    (∀ j : Fin 4, bundleSumNat (P_v2 2) (bundle v2Part2 j) ≤ maskCost (P_v2 2) 76) ∧
    (∀ j : Fin 4, bundleSumNat (P_v2 3) (bundle v2Part2 j) ≤ maskCost (P_v2 3) 76) ∧
    (binWeight (bundle v2Part0 0) = 1028) ∧
    (binWeight (bundle v2Part2 3) = 76) := by
  decide

def ordP0 : List (Fin 11) := [10, 7, 1, 5, 3, 9, 2, 8, 6, 0, 4]
def ordP2 : List (Fin 11) := [10, 7, 1, 5, 3, 9, 2, 6, 8, 0, 4]

private theorem ordP0_ok : ordP0.Nodup ∧ ∀ e : Fin 11, e ∈ ordP0 := by decide
private theorem ordP2_ok : ordP2.Nodup ∧ ∀ e : Fin 11, e ∈ ordP2 := by decide

private theorem v2_no_lt_0 :
    noCoverLe4Go (prepLe4 (ordP0.map fun e => (P_v2 0 e, P_v2 0 e, P_v2 0 e, P_v2 0 e)))
      (maskCost (P_v2 0) 1028 - 1) (maskCost (P_v2 0) 1028 - 1)
      (maskCost (P_v2 0) 1028 - 1) (maskCost (P_v2 0) 1028 - 1) = true := by
  decide

private theorem v2_no_lt_2 :
    noCoverLe4Go (prepLe4 (ordP2.map fun e => (P_v2 2 e, P_v2 2 e, P_v2 2 e, P_v2 2 e)))
      (maskCost (P_v2 2) 76 - 1) (maskCost (P_v2 2) 76 - 1)
      (maskCost (P_v2 2) 76 - 1) (maskCost (P_v2 2) 76 - 1) = true := by
  decide

private theorem P_v2_0_eq_1 : P_v2 0 = P_v2 1 := by decide
private theorem P_v2_2_eq_3 : P_v2 2 = P_v2 3 := by decide

private theorem v2_thresholds_on_P :
    (choresMMS (toReal P_v2) 0 = bundleSum (toReal P_v2 0) (finsetOfMask 11 1028)) ∧
    (choresMMS (toReal P_v2) 1 = bundleSum (toReal P_v2 1) (finsetOfMask 11 1028)) ∧
    (choresMMS (toReal P_v2) 2 = bundleSum (toReal P_v2 2) (finsetOfMask 11 76)) ∧
    (choresMMS (toReal P_v2) 3 = bundleSum (toReal P_v2 3) (finsetOfMask 11 76)) := by
  have helper : ∀ (i : Fin 4) (mask : ℕ) (P : Allocation 4 11) (j0 : Fin 4),
      mask < 2 ^ 11 →
      binWeight (bundle P j0) = mask →
      (∀ j, bundleSumNat (P_v2 i) (bundle P j) ≤ maskCost (P_v2 i) mask) →
      1 ≤ maskCost (P_v2 i) mask →
      (∀ Q : Allocation 4 11, ∃ j, maskCost (P_v2 i) mask ≤ bundleSumNat (P_v2 i) (bundle Q j)) →
      choresMMS (toReal P_v2) i = bundleSum (toReal P_v2 i) (finsetOfMask 11 mask) := by
    intro i mask P j0 hm hbw hP hpos hQ
    apply le_antisymm
    · refine (choresMMS_le_max (toReal P_v2) i P).trans (ciSup_le fun j => ?_)
      change bundleValue (toReal P_v2) i P j ≤ _
      rw [bundleSumNat_toReal_eq]
      unfold toReal
      rw [bundleSum_toReal, bundleSum_finsetOfMask]
      exact_mod_cast hP j
    · refine le_ciInf fun Q => ?_
      obtain ⟨j, hj⟩ := hQ Q
      refine le_trans ?_ (le_ciSup (f := fun k => bundleValue (toReal P_v2) i Q k)
        (Finite.bddAbove_range _) j)
      change _ ≤ bundleValue (toReal P_v2) i Q j
      rw [bundleSumNat_toReal_eq]
      unfold toReal
      rw [bundleSum_toReal, bundleSum_finsetOfMask]
      exact_mod_cast hj
  have hQ0 : ∀ Q : Allocation 4 11, ∃ j, maskCost (P_v2 0) 1028 ≤ bundleSumNat (P_v2 0) (bundle Q j) := by
    intro Q
    by_contra! hlt
    apply no_four_way_cover_bb ordP0 ordP0_ok.1 ordP0_ok.2 v2_no_lt_0 Q
    have hpos : 0 < maskCost (P_v2 0) 1028 := by decide
    refine ⟨by have := hlt 0; omega, by have := hlt 1; omega,
      by have := hlt 2; omega, by have := hlt 3; omega⟩
  have hQ2 : ∀ Q : Allocation 4 11, ∃ j, maskCost (P_v2 2) 76 ≤ bundleSumNat (P_v2 2) (bundle Q j) := by
    intro Q
    by_contra! hlt
    apply no_four_way_cover_bb ordP2 ordP2_ok.1 ordP2_ok.2 v2_no_lt_2 Q
    have hpos : 0 < maskCost (P_v2 2) 76 := by decide
    refine ⟨by have := hlt 0; omega, by have := hlt 1; omega,
      by have := hlt 2; omega, by have := hlt 3; omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact helper 0 1028 v2Part0 0 (by decide) v2_p0_masks.2.2.2.2.1 v2_p0_masks.1 (by decide) hQ0
  · refine helper 1 1028 v2Part0 0 (by decide) v2_p0_masks.2.2.2.2.1 v2_p0_masks.2.1 (by decide) ?_
    intro Q; simpa only [← P_v2_0_eq_1] using hQ0 Q
  · exact helper 2 76 v2Part2 3 (by decide) v2_p0_masks.2.2.2.2.2 v2_p0_masks.2.2.1 (by decide) hQ2
  · refine helper 3 76 v2Part2 3 (by decide) v2_p0_masks.2.2.2.2.2 v2_p0_masks.2.2.2.1 (by decide) ?_
    intro Q; simpa only [← P_v2_2_eq_3] using hQ2 Q

theorem v2_mms_transfer {v : Valuation 4 11} (hv : v ∈ CompatClass R_chore4_v2) :
    choresMMS v 0 = bundleSum (v 0) (finsetOfMask 11 1028) ∧
    choresMMS v 1 = bundleSum (v 1) (finsetOfMask 11 1028) ∧
    choresMMS v 2 = bundleSum (v 2) (finsetOfMask 11 76) ∧
    choresMMS v 3 = bundleSum (v 3) (finsetOfMask 11 76) := by
  have hsame : SameRanking (toReal P_v2) v := hv.2.symm
  have transfer : ∀ (i : Fin 4) (mask : ℕ) (P : Allocation 4 11) (j0 : Fin 4),
      mask < 2 ^ 11 →
      binWeight (bundle P j0) = mask →
      (∀ j, bundleSumNat (P_v2 i) (bundle P j) ≤ maskCost (P_v2 i) mask) →
      choresMMS (toReal P_v2) i = bundleSum (toReal P_v2 i) (finsetOfMask 11 mask) →
      choresMMS v i = bundleSum (v i) (finsetOfMask 11 mask) := by
    intro i mask P j0 hm hbw hP hmms
    have hiff := (sameRanking_iff (toReal P_v2) v).mp hsame i
    apply le_antisymm
    · refine (choresMMS_le_max v i P).trans (ciSup_le fun j => ?_)
      have h1 : bundleSum (toReal P_v2 i) (bundle P j) ≤
          bundleSum (toReal P_v2 i) (finsetOfMask 11 mask) := by
        unfold toReal
        rw [bundleSum_toReal, bundleSum_toReal, bundleSum_finsetOfMask]
        exact_mod_cast hP j
      exact (hiff _ _).mp h1
    · refine le_ciInf fun Q => ?_
      have hex : ∃ j, bundleSum (toReal P_v2 i) (finsetOfMask 11 mask) ≤
          bundleSum (toReal P_v2 i) (bundle Q j) := by
        by_contra! hlt
        obtain ⟨jmax, hjmax⟩ := exists_eq_ciSup_of_finite (f := fun j => bundleValue (toReal P_v2) i Q j)
        have : (⨆ j, bundleValue (toReal P_v2) i Q j) < choresMMS (toReal P_v2) i := by
          rw [← hjmax, hmms]; exact hlt jmax
        exact (not_le_of_gt this) (choresMMS_le_max (toReal P_v2) i Q)
      obtain ⟨j, hj⟩ := hex
      exact ((hiff _ _).mp hj).trans (le_ciSup (f := fun k => bundleValue v i Q k)
        (Finite.bddAbove_range _) j)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact transfer 0 1028 v2Part0 0 (by decide) v2_p0_masks.2.2.2.2.1 v2_p0_masks.1 v2_thresholds_on_P.1
  · exact transfer 1 1028 v2Part0 0 (by decide) v2_p0_masks.2.2.2.2.1 v2_p0_masks.2.1 v2_thresholds_on_P.2.1
  · exact transfer 2 76 v2Part2 3 (by decide) v2_p0_masks.2.2.2.2.2 v2_p0_masks.2.2.1 v2_thresholds_on_P.2.2.1
  · exact transfer 3 76 v2Part2 3 (by decide) v2_p0_masks.2.2.2.2.2 v2_p0_masks.2.2.2.1 v2_thresholds_on_P.2.2.2

def v2DualTerms : List (ℕ × ℕ × ℕ) :=
  [(18, 33, 12), (3, 12, 6), (129, 276, 5), (400, 73, 1),
   (386, 525, 12), (1297, 194, 18), (1584, 78, 8), (1824, 91, 4)]

private theorem v2_fixed_bundles :
    bundle v2FixedAlloc 0 = finsetOfMask 11 136 ∧
    bundle v2FixedAlloc 1 = finsetOfMask 11 7 ∧
    bundle v2FixedAlloc 2 = finsetOfMask 11 1296 ∧
    bundle v2FixedAlloc 3 = finsetOfMask 11 608 := by
  decide

private theorem v2_rank_checks_P :
    maskCost (P_v2 0) 136 ≤ maskCost (P_v2 0) 1028 ∧
    maskCost (P_v2 1) 7 ≤ maskCost (P_v2 1) 1028 ∧
    maskCost (P_v2 3) 608 ≤ maskCost (P_v2 3) 1296 ∧
    v2DualTerms.all (fun (u, v, _) => Nat.ble (maskCost (P_v2 2) u) (maskCost (P_v2 2) v)) = true := by
  decide

private theorem v2_dual_coordinate_identity :
    ∀ e : Fin 11,
      (v2DualTerms.map (fun (u, v, w) =>
        (w : ℤ) * ((if v.testBit e.val then 1 else 0) - (if u.testBit e.val then 1 else 0)))).sum =
      31 * (if (76 : ℕ).testBit e.val then 1 else 0) -
        30 * (if (1296 : ℕ).testBit e.val then 1 else 0) := by
  decide

theorem v2_upper_bound :
    ClassChoresDistortionAtMost R_chore4_v2 v2FixedAlloc (31 / 30 : ℝ) := by
  intro v hv
  have hmms := v2_mms_transfer hv
  have hsame := (sameRanking_iff (toReal P_v2) v).mp hv.2.symm
  have hacc : choresAcceptable v (31 / 30) v2FixedAlloc := by
    intro i
    have hdual_row (k : Fin 4) (hk : k = 2 ∨ k = 3) :
        30 * bundleSum (v k) (finsetOfMask 11 1296) ≤
          31 * bundleSum (v k) (finsetOfMask 11 76) := by
      have hterm : ∀ t ∈ v2DualTerms,
          (t.2.2 : ℝ) * (bundleSum (v k) (finsetOfMask 11 t.2.1) -
            bundleSum (v k) (finsetOfMask 11 t.1)) ≥ 0 := by
        intro t ht
        have hP_le : bundleSum (toReal P_v2 k) (finsetOfMask 11 t.1) ≤
            bundleSum (toReal P_v2 k) (finsetOfMask 11 t.2.1) := by
          unfold toReal
          rw [bundleSum_toReal, bundleSum_toReal, bundleSum_finsetOfMask, bundleSum_finsetOfMask]
          have hall := List.all_eq_true.mp v2_rank_checks_P.2.2.2 t ht
          have hk_eq : P_v2 k = P_v2 2 := by rcases hk with rfl | rfl <;> [rfl; exact P_v2_2_eq_3.symm]
          rw [hk_eq]
          exact_mod_cast Nat.ble_eq.mp hall
        have hv_le := (hsame k (finsetOfMask 11 t.1) (finsetOfMask 11 t.2.1)).mp hP_le
        exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hv_le)
      have hsum_nn : 0 ≤ (v2DualTerms.map fun t =>
          (t.2.2 : ℝ) * (bundleSum (v k) (finsetOfMask 11 t.2.1) -
            bundleSum (v k) (finsetOfMask 11 t.1))).sum :=
        List.sum_nonneg fun x hx => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
          exact hterm t ht
      have hsum_id : (v2DualTerms.map fun t =>
          (t.2.2 : ℝ) * (bundleSum (v k) (finsetOfMask 11 t.2.1) -
            bundleSum (v k) (finsetOfMask 11 t.1))).sum =
          31 * bundleSum (v k) (finsetOfMask 11 76) -
            30 * bundleSum (v k) (finsetOfMask 11 1296) := by
        have hmask_sum (mask : ℕ) :
            bundleSum (v k) (finsetOfMask 11 mask) =
              ∑ e : Fin 11, (if mask.testBit e.val then (1 : ℝ) else 0) * v k e := by
          unfold bundleSum finsetOfMask
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> ring
        simp_rw [hmask_sum]
        have hswap : ∀ (L : List (ℕ × ℕ × ℕ)),
            (L.map fun t => (t.2.2 : ℝ) *
              (∑ e : Fin 11, (if t.2.1.testBit e.val then (1 : ℝ) else 0) * v k e -
               ∑ e : Fin 11, (if t.1.testBit e.val then (1 : ℝ) else 0) * v k e)).sum =
            ∑ e : Fin 11, ((L.map fun t =>
              (t.2.2 : ℝ) * ((if t.2.1.testBit e.val then (1 : ℝ) else 0) -
                (if t.1.testBit e.val then (1 : ℝ) else 0))).sum) * v k e := by
          intro L
          induction L with
          | nil => simp
          | cons hd tl ih =>
            rw [List.map_cons, List.sum_cons, ih]
            conv_lhs => arg 1; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [List.map_cons, List.sum_cons]
            ring
        rw [hswap v2DualTerms]
        have hid_real : ∀ e : Fin 11,
            (v2DualTerms.map fun t =>
              (t.2.2 : ℝ) * ((if t.2.1.testBit e.val then (1 : ℝ) else 0) -
                (if t.1.testBit e.val then (1 : ℝ) else 0))).sum =
            31 * (if (76 : ℕ).testBit e.val then (1 : ℝ) else 0) -
              30 * (if (1296 : ℕ).testBit e.val then (1 : ℝ) else 0) := by
          intro e
          have hid := congrArg (fun z : ℤ => (z : ℝ)) (v2_dual_coordinate_identity e)
          push_cast at hid
          convert hid using 1
          induction v2DualTerms with
          | nil => simp
          | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            split_ifs <;> norm_num
        simp_rw [hid_real, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      linarith
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hi4 with rfl | rfl | rfl | rfl
    · dsimp only [bundleValue]
      rw [v2_fixed_bundles.1, hmms.1]
      have hP : bundleSum (toReal P_v2 0) (finsetOfMask 11 136) ≤
          bundleSum (toReal P_v2 0) (finsetOfMask 11 1028) := by
        unfold toReal
        rw [bundleSum_toReal, bundleSum_toReal, bundleSum_finsetOfMask, bundleSum_finsetOfMask]
        exact_mod_cast v2_rank_checks_P.1
      have hle := (hsame 0 _ _).mp hP
      have hmm_nn := choresMMS_nonneg hv.1 0
      rw [hmms.1] at hmm_nn
      linarith
    · dsimp only [bundleValue]
      rw [v2_fixed_bundles.2.1, hmms.2.1]
      have hP : bundleSum (toReal P_v2 1) (finsetOfMask 11 7) ≤
          bundleSum (toReal P_v2 1) (finsetOfMask 11 1028) := by
        unfold toReal
        rw [bundleSum_toReal, bundleSum_toReal, bundleSum_finsetOfMask, bundleSum_finsetOfMask]
        exact_mod_cast v2_rank_checks_P.2.1
      have hle := (hsame 1 _ _).mp hP
      have hmm_nn := choresMMS_nonneg hv.1 1
      rw [hmms.2.1] at hmm_nn
      linarith
    · dsimp only [bundleValue]
      rw [v2_fixed_bundles.2.2.1, hmms.2.2.1]
      have hd := hdual_row 2 (Or.inl rfl)
      linarith
    · dsimp only [bundleValue]
      rw [v2_fixed_bundles.2.2.2, hmms.2.2.2]
      have hP : bundleSum (toReal P_v2 3) (finsetOfMask 11 608) ≤
          bundleSum (toReal P_v2 3) (finsetOfMask 11 1296) := by
        unfold toReal
        rw [bundleSum_toReal, bundleSum_toReal, bundleSum_finsetOfMask, bundleSum_finsetOfMask]
        exact_mod_cast v2_rank_checks_P.2.2.1
      have hle := (hsame 3 _ _).mp hP
      have hd := hdual_row 3 (Or.inr rfl)
      linarith
  have hloss : choresLoss v2FixedAlloc v ≤ 31 / 30 :=
    (choresLoss_le_iff hv.1 (by norm_num) v2FixedAlloc).mpr hacc
  calc choresLoss v2FixedAlloc v ≤ (31 / 30 : ℝ) * 1 := by linarith
    _ ≤ (31 / 30 : ℝ) * choresAlphaOpt v :=
      mul_le_mul_of_nonneg_left (one_le_choresAlphaOpt v) (by norm_num)

theorem v2_exact_distortion :
    ClassChoresDistortionAtMost R_chore4_v2 v2FixedAlloc (31 / 30 : ℝ) ∧
    ClassChoresDistortionAtLeast R_chore4_v2 (31 / 30 : ℝ) :=
  ⟨v2_upper_bound, four_chores_v2_lower⟩

end CompMMS.V2Class

/-! ## Section 5: Ordered Equal-Weight Reduction and Finite Item Reduction -/

namespace CompMMS.OrderedReduction

open CompMMS

/-- Zero-padding a valuation from `m` items to `m'` items (`m ≤ m'`). -/
def zeroPad {n m m' : ℕ} (_hm : m ≤ m') (v : Valuation n m) : Valuation n m' :=
  fun i e => if he : e.val < m then v i ⟨e.val, he⟩ else 0

theorem zeroPad_nonneg {n m m' : ℕ} {hm : m ≤ m'} {v : Valuation n m} (hv : Nonneg v) :
    Nonneg (zeroPad hm v) := by
  intro i e
  unfold zeroPad
  split_ifs
  · exact hv i _
  · exact le_rfl

private def restrictSubset {m m' : ℕ} (hm : m ≤ m') (S : Finset (Fin m')) : Finset (Fin m) :=
  Finset.univ.filter fun e => (⟨e.val, lt_of_lt_of_le e.isLt hm⟩ : Fin m') ∈ S

private def embedSubset {m m' : ℕ} (hm : m ≤ m') (S : Finset (Fin m)) : Finset (Fin m') :=
  S.image fun e => ⟨e.val, lt_of_lt_of_le e.isLt hm⟩

private theorem bundleSum_zeroPad {n m m' : ℕ} (hm : m ≤ m') (v : Valuation n m)
    (i : Fin n) (S : Finset (Fin m')) :
    bundleSum (zeroPad hm v i) S = bundleSum (v i) (restrictSubset hm S) := by
  unfold bundleSum zeroPad restrictSubset
  have hsub : ∑ e ∈ S, (if he : e.val < m then v i ⟨e.val, he⟩ else 0) =
      ∑ e ∈ S.filter (fun e : Fin m' => e.val < m),
        (if he : e.val < m then v i ⟨e.val, he⟩ else 0) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro e he hnot
    simp only [Finset.mem_filter, not_and] at hnot
    have hge : ¬ e.val < m := hnot he
    simp [hge]
  rw [hsub]
  symm
  refine Finset.sum_bij (fun e _ => ⟨e.val, lt_of_lt_of_le e.isLt hm⟩) ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact Finset.mem_filter.mpr ⟨he, e.isLt⟩
  · intro a _ b _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro e' he'
    obtain ⟨he'S, he'lt⟩ := Finset.mem_filter.mp he'
    refine ⟨⟨e'.val, he'lt⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact he'S
  · intro e _
    simp [e.isLt]

private def extendAlloc {n m m' : ℕ} [NeZero n] (_hm : m ≤ m') (A : Allocation n m) :
    Allocation n m' :=
  fun e => if he : e.val < m then A ⟨e.val, he⟩ else 0

private def restrictAlloc {n m m' : ℕ} (hm : m ≤ m') (A' : Allocation n m') :
    Allocation n m :=
  fun e => A' ⟨e.val, lt_of_lt_of_le e.isLt hm⟩

private theorem restrictSubset_extendAlloc {n m m' : ℕ} [NeZero n] (hm : m ≤ m')
    (A : Allocation n m) (j : Fin n) :
    restrictSubset hm (bundle (extendAlloc hm A) j) = bundle A j := by
  ext e
  dsimp only [restrictSubset, bundle]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only [extendAlloc]
  simp [e.isLt]

private theorem restrictSubset_bundle_restrictAlloc {n m m' : ℕ} (hm : m ≤ m')
    (A' : Allocation n m') (j : Fin n) :
    restrictSubset hm (bundle A' j) = bundle (restrictAlloc hm A') j := by
  ext e
  dsimp only [restrictSubset, bundle]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only [restrictAlloc]
  exact Iff.rfl

theorem zeroPad_choresMMS {n m m' : ℕ} [NeZero n] (hm : m ≤ m')
    (v : Valuation n m) (i : Fin n) :
    choresMMS (zeroPad hm v) i = choresMMS v i := by
  apply le_antisymm
  · obtain ⟨P, hP⟩ := exists_choresMMS_partition v i
    refine (ciInf_le (Finite.bddBelow_range _) (extendAlloc hm P)).trans ?_
    refine ciSup_le fun j => ?_
    dsimp only [bundleValue]
    rw [bundleSum_zeroPad, restrictSubset_extendAlloc, ← hP]
    exact le_ciSup (f := fun k => bundleValue v i P k) (Finite.bddAbove_range _) j
  · refine le_ciInf fun A' => ?_
    refine (ciInf_le (Finite.bddBelow_range _) (restrictAlloc hm A')).trans ?_
    refine ciSup_le fun j => ?_
    dsimp only [bundleValue]
    rw [← restrictSubset_bundle_restrictAlloc, ← bundleSum_zeroPad]
    exact le_ciSup (f := fun k => bundleValue (zeroPad hm v) i A' k)
      (Finite.bddAbove_range _) j

theorem zeroPad_goodsMMS {n m m' : ℕ} [NeZero n] (hm : m ≤ m')
    (v : Valuation n m) (i : Fin n) :
    goodsMMS (zeroPad hm v) i = goodsMMS v i := by
  apply le_antisymm
  · refine ciSup_le fun A' => ?_
    refine le_trans (le_ciInf fun j => ?_) (le_ciSup (f := fun A => ⨅ j, bundleValue v i A j)
      (Finite.bddAbove_range _) (restrictAlloc hm A'))
    refine (ciInf_le (Finite.bddBelow_range _) j).trans_eq ?_
    dsimp only [bundleValue]
    rw [bundleSum_zeroPad, restrictSubset_bundle_restrictAlloc]
  · obtain ⟨P, hP⟩ := exists_goodsMMS_partition v i
    refine le_trans ?_ (le_ciSup (f := fun A' => ⨅ j, bundleValue (zeroPad hm v) i A' j)
      (Finite.bddAbove_range _) (extendAlloc hm P))
    refine le_ciInf fun j => ?_
    dsimp only [bundleValue]
    rw [bundleSum_zeroPad, restrictSubset_extendAlloc, ← hP]
    exact ciInf_le (Finite.bddBelow_range _) j

theorem zeroPad_choresAcceptable_iff {n m m' : ℕ} [NeZero n] (hm : m ≤ m')
    (v : Valuation n m) (r : ℝ) :
    (∃ A' : Allocation n m', choresAcceptable (zeroPad hm v) r A') ↔
      ∃ A : Allocation n m, choresAcceptable v r A := by
  constructor
  · rintro ⟨A', hA'⟩
    refine ⟨restrictAlloc hm A', fun i => ?_⟩
    have hi := hA' i
    dsimp only [bundleValue] at hi ⊢
    rw [bundleSum_zeroPad, restrictSubset_bundle_restrictAlloc, zeroPad_choresMMS] at hi
    exact hi
  · rintro ⟨A, hA⟩
    refine ⟨extendAlloc hm A, fun i => ?_⟩
    have hi := hA i
    dsimp only [bundleValue] at hi ⊢
    rw [bundleSum_zeroPad, restrictSubset_extendAlloc, zeroPad_choresMMS]
    exact hi

theorem zeroPad_goodsAcceptable_iff {n m m' : ℕ} [NeZero n] (hm : m ≤ m')
    (v : Valuation n m) (r : ℝ) :
    (∃ A' : Allocation n m', goodsAcceptable (zeroPad hm v) r A') ↔
      ∃ A : Allocation n m, goodsAcceptable v r A := by
  constructor
  · rintro ⟨A', hA'⟩
    refine ⟨restrictAlloc hm A', fun i => ?_⟩
    have hi := hA' i
    dsimp only [bundleValue] at hi ⊢
    rw [bundleSum_zeroPad, restrictSubset_bundle_restrictAlloc, zeroPad_goodsMMS] at hi
    exact hi
  · rintro ⟨A, hA⟩
    refine ⟨extendAlloc hm A, fun i => ?_⟩
    have hi := hA i
    dsimp only [bundleValue] at hi ⊢
    rw [bundleSum_zeroPad, restrictSubset_extendAlloc, zeroPad_goodsMMS]
    exact hi

/-- Scaling each agent's row by a nonnegative scalar `s i`. -/
def scaleValuation {n m : ℕ} (s : Fin n → ℝ) (v : Valuation n m) : Valuation n m :=
  fun i e => s i * v i e

private theorem bundleValue_scale {n m : ℕ} (s : Fin n → ℝ) (v : Valuation n m)
    (i : Fin n) (A : Allocation n m) (j : Fin n) :
    bundleValue (scaleValuation s v) i A j = s i * bundleValue v i A j := by
  unfold bundleValue scaleValuation bundleSum
  rw [Finset.mul_sum]

theorem scale_choresMMS {n m : ℕ} [NeZero n] (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i)
    (v : Valuation n m) (i : Fin n) :
    choresMMS (scaleValuation s v) i = s i * choresMMS v i := by
  rcases eq_or_lt_of_le (hs i) with h0 | hpos
  · have hzero : ∀ A j, bundleValue (scaleValuation s v) i A j = 0 := fun A j => by
      rw [bundleValue_scale, ← h0, zero_mul]
    rw [← h0, zero_mul]
    simp only [choresMMS, hzero, ciSup_const, ciInf_const]
  · apply le_antisymm
    · obtain ⟨P, hP⟩ := exists_choresMMS_partition v i
      refine (ciInf_le (Finite.bddBelow_range _) P).trans ?_
      refine ciSup_le fun j => ?_
      rw [bundleValue_scale, ← hP]
      exact mul_le_mul_of_nonneg_left
        (le_ciSup (f := fun k => bundleValue v i P k) (Finite.bddAbove_range _) j) hpos.le
    · rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hpos)]
      rw [inv_mul_cancel_left₀ hpos.ne']
      obtain ⟨Q, hQ⟩ := exists_choresMMS_partition (scaleValuation s v) i
      refine (ciInf_le (Finite.bddBelow_range _) Q).trans ?_
      refine ciSup_le fun j => ?_
      have hj := le_ciSup (f := fun k => bundleValue (scaleValuation s v) i Q k)
        (Finite.bddAbove_range _) j
      rw [hQ] at hj
      rw [bundleValue_scale] at hj
      calc bundleValue v i Q j = (s i)⁻¹ * (s i * bundleValue v i Q j) := by
            rw [inv_mul_cancel_left₀ hpos.ne']
        _ ≤ (s i)⁻¹ * choresMMS (scaleValuation s v) i :=
            mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr hpos.le)

theorem scale_goodsMMS {n m : ℕ} [NeZero n] (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i)
    (v : Valuation n m) (i : Fin n) :
    goodsMMS (scaleValuation s v) i = s i * goodsMMS v i := by
  rcases eq_or_lt_of_le (hs i) with h0 | hpos
  · have hzero : ∀ A j, bundleValue (scaleValuation s v) i A j = 0 := fun A j => by
      rw [bundleValue_scale, ← h0, zero_mul]
    rw [← h0, zero_mul]
    simp only [goodsMMS, hzero, ciInf_const, ciSup_const]
  · apply le_antisymm
    · refine ciSup_le fun Q => ?_
      obtain ⟨j0, hj0⟩ := exists_eq_ciInf_of_finite (f := fun j => bundleValue v i Q j)
      calc ⨅ j, bundleValue (scaleValuation s v) i Q j
          ≤ bundleValue (scaleValuation s v) i Q j0 := ciInf_le (Finite.bddBelow_range _) j0
        _ = s i * bundleValue v i Q j0 := bundleValue_scale s v i Q j0
        _ = s i * ⨅ j, bundleValue v i Q j := by rw [hj0]
        _ ≤ s i * goodsMMS v i := mul_le_mul_of_nonneg_left
            (le_ciSup (f := fun A => ⨅ j, bundleValue v i A j) (Finite.bddAbove_range _) Q) hpos.le
    · obtain ⟨P, hP⟩ := exists_goodsMMS_partition v i
      refine le_trans ?_ (le_ciSup (f := fun A => ⨅ j, bundleValue (scaleValuation s v) i A j)
        (Finite.bddAbove_range _) P)
      refine le_ciInf fun j => ?_
      rw [bundleValue_scale, ← hP]
      exact mul_le_mul_of_nonneg_left (ciInf_le (Finite.bddBelow_range _) j) hpos.le

theorem scale_choresAcceptable_iff {n m : ℕ} [NeZero n] (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (v : Valuation n m) (r : ℝ) (A : Allocation n m) :
    choresAcceptable (scaleValuation s v) r A ↔ choresAcceptable v r A := by
  refine forall_congr' fun i => ?_
  rw [bundleValue_scale, scale_choresMMS s (fun j => (hs j).le) v i]
  constructor
  · intro h; nlinarith [hs i]
  · intro h; nlinarith [hs i]

theorem scale_goodsAcceptable_iff {n m : ℕ} [NeZero n] (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (v : Valuation n m) (r : ℝ) (A : Allocation n m) :
    goodsAcceptable (scaleValuation s v) r A ↔ goodsAcceptable v r A := by
  refine forall_congr' fun i => ?_
  rw [bundleValue_scale, scale_goodsMMS s (fun j => (hs j).le) v i]
  constructor
  · intro h; nlinarith [hs i]
  · intro h; nlinarith [hs i]

/-- Eliminating empty blocks in a chore MMS partition when `n ≤ m`. -/
theorem nonempty_chores_partition {n m : ℕ} [NeZero n] (hnm : n ≤ m)
    {c : Fin m → ℝ} (hc : ∀ e, 0 ≤ c e) {P0 : Allocation n m} {T : ℝ}
    (hP0 : ∀ j, bundleSum c (bundle P0 j) ≤ T) :
    ∃ P : Allocation n m, (∀ j, (bundle P j).Nonempty) ∧ ∀ j, bundleSum c (bundle P j) ≤ T := by
  classical
  let valid := (Finset.univ : Finset (Allocation n m)).filter fun P =>
    ∀ j, bundleSum c (bundle P j) ≤ T
  have hv_ne : valid.Nonempty := ⟨P0, Finset.mem_filter.mpr ⟨Finset.mem_univ P0, hP0⟩⟩
  let cnt (P : Allocation n m) : ℕ := (Finset.univ.filter fun j : Fin n => (bundle P j).Nonempty).card
  obtain ⟨P, hP_mem, hP_max⟩ := Finset.exists_max_image valid cnt hv_ne
  have hP_ok : ∀ j, bundleSum c (bundle P j) ≤ T := (Finset.mem_filter.mp hP_mem).2
  by_contra hnot
  have hex_empty : ∃ j0, bundle P j0 = ∅ := by
    by_contra! hne
    exact hnot ⟨P, hne, hP_ok⟩
  obtain ⟨j0, hj0⟩ := hex_empty
  have hsum_card : ∑ j : Fin n, (bundle P j).card = m := by
    have := sum_bundles (fun _ : Fin m => (1 : ℕ)) P
    simpa using this
  have hex_big : ∃ j1 : Fin n, 2 ≤ (bundle P j1).card := by
    by_contra! hlt
    have hsum_le : ∑ j : Fin n, (bundle P j).card ≤ ∑ j : Fin n, if j = j0 then 0 else 1 := by
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with hj
      · subst hj; simp [hj0]
      · have := hlt j; omega
    have hsum_rhs : (∑ j : Fin n, if j = j0 then 0 else 1) = n - 1 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
    have hn : 1 ≤ n := NeZero.pos n
    omega
  obtain ⟨j1, hj1⟩ := hex_big
  have hjne : j1 ≠ j0 := by intro h; rw [h, hj0] at hj1; simp at hj1
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (bundle P j1).card)
  have hPe : P e = j1 := (Finset.mem_filter.mp he).2
  let P' : Allocation n m := Function.update P e j0
  have hb0 : bundle P' j0 = {e} := by
    ext x
    simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, P']
    by_cases hx : x = e
    · subst hx; simp
    · simp only [Function.update_of_ne hx]
      constructor
      · intro hxj0
        have : x ∈ bundle P j0 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxj0⟩
        rw [hj0] at this; simp at this
      · intro h; exact absurd h hx
  have hb1 : bundle P' j1 = (bundle P j1).erase e := by
    ext x
    simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, P']
    by_cases hx : x = e
    · subst hx; simp [hjne.symm]
    · simp [hx]
  have hb_other : ∀ j, j ≠ j0 → j ≠ j1 → bundle P' j = bundle P j := by
    intro j h0 h1
    ext x
    simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and, P']
    by_cases hx : x = e
    · subst hx; simp [h0.symm, h1.symm, hPe]
    · simp only [Function.update_apply, hx, ↓reduceIte]
  have hP'_ok : ∀ j, bundleSum c (bundle P' j) ≤ T := by
    intro j
    by_cases h0 : j = j0
    · subst h0
      rw [hb0]
      unfold bundleSum
      rw [Finset.sum_singleton]
      exact (Finset.single_le_sum (fun x _ => hc x) he).trans (hP_ok j1)
    · by_cases h1 : j = j1
      · subst h1
        rw [hb1]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset e _)
          fun x _ _ => hc x).trans (hP_ok j)
      · rw [hb_other j h0 h1]
        exact hP_ok j
  have hP'_mem : P' ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ P', hP'_ok⟩
  have hfilter_eq : (Finset.univ.filter fun j : Fin n => (bundle P' j).Nonempty) =
      insert j0 (Finset.univ.filter fun j : Fin n => (bundle P j).Nonempty) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases h0 : j = j0
    · subst h0; simp [hb0]
    · by_cases h1 : j = j1
      · subst h1
        have hne1 : (bundle P' j).Nonempty := by
          rw [hb1]
          exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem he]; omega)
        have hne_old : (bundle P j).Nonempty := ⟨e, he⟩
        simp [h0, hne1, hne_old]
      · simp [h0, hb_other j h0 h1]
  have hj0_not : j0 ∉ Finset.univ.filter fun j : Fin n => (bundle P j).Nonempty := by
    simp [hj0]
  have hcnt_gt : cnt P < cnt P' := by
    dsimp only [cnt]
    rw [hfilter_eq, Finset.card_insert_of_notMem hj0_not]
    omega
  exact absurd (hP_max P' hP'_mem) (not_le_of_gt hcnt_gt)

/-- Single-row uniform chore weight adjustment (`c' ≥ c` with all `P`-blocks equal to `1`). -/
theorem uniform_chores_row {n m : ℕ} [NeZero n] {c : Fin m → ℝ} (hc : ∀ e, 0 ≤ c e)
    (P : Allocation n m) (hne : ∀ j, (bundle P j).Nonempty)
    (hP : ∀ j, bundleSum c (bundle P j) ≤ 1)
    (hmms : (⨅ Q : Allocation n m, ⨆ j : Fin n, bundleSum c (bundle Q j)) = 1) :
    ∃ c' : Fin m → ℝ, (∀ e, c e ≤ c' e) ∧ (∀ e, 0 ≤ c' e) ∧
      (∀ j, bundleSum c' (bundle P j) = 1) ∧
      (⨅ Q : Allocation n m, ⨆ j : Fin n, bundleSum c' (bundle Q j)) = 1 := by
  classical
  let rep : Fin n → Fin m := fun j => Classical.choose (hne j)
  have hrep : ∀ j, rep j ∈ bundle P j := fun j => Classical.choose_spec (hne j)
  let c' : Fin m → ℝ := fun e =>
    if e = rep (P e) then c e + (1 - bundleSum c (bundle P (P e))) else c e
  refine ⟨c', ?_, ?_, ?_, ?_⟩
  · intro e
    dsimp only [c']
    split_ifs
    · linarith [hP (P e)]
    · exact le_rfl
  · intro e
    have hle : c e ≤ c' e := by
      dsimp only [c']
      split_ifs
      · linarith [hP (P e)]
      · exact le_rfl
    exact (hc e).trans hle
  · intro j
    unfold bundleSum
    have hsum : ∑ e ∈ bundle P j, c' e =
        ∑ e ∈ bundle P j, (c e + if e = rep j then 1 - bundleSum c (bundle P j) else 0) := by
      refine Finset.sum_congr rfl fun e he => ?_
      have hPe : P e = j := (Finset.mem_filter.mp he).2
      dsimp only [c']
      rw [hPe]
      split_ifs <;> ring
    rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [hrep j, ↓reduceIte]
    unfold bundleSum
    ring
  · apply le_antisymm
    · refine (ciInf_le (Finite.bddBelow_range _) P).trans (ciSup_le fun j => ?_)
      have hj : bundleSum c' (bundle P j) = 1 := by
        unfold bundleSum
        have hsum : ∑ e ∈ bundle P j, c' e =
            ∑ e ∈ bundle P j, (c e + if e = rep j then 1 - bundleSum c (bundle P j) else 0) := by
          refine Finset.sum_congr rfl fun e he => ?_
          have hPe : P e = j := (Finset.mem_filter.mp he).2
          dsimp only [c']
          rw [hPe]
          split_ifs <;> ring
        rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [hrep j, ↓reduceIte]
        unfold bundleSum
        ring
      exact le_of_eq hj
    · rw [← hmms]
      refine le_ciInf fun Q => ?_
      refine (ciInf_le (Finite.bddBelow_range _) Q).trans (ciSup_le fun j => ?_)
      have hle : bundleSum c (bundle Q j) ≤ bundleSum c' (bundle Q j) :=
        Finset.sum_le_sum fun e _ => by
          dsimp only [c']
          split_ifs
          · linarith [hP (P e)]
          · exact le_rfl
      exact hle.trans (le_ciSup (f := fun k => bundleSum c' (bundle Q k)) (Finite.bddAbove_range _) j)

/-- Single-row uniform good weight adjustment (`0 ≤ c' ≤ c` with all `P`-blocks equal to `1`). -/
theorem uniform_goods_row {n m : ℕ} [NeZero n] {c : Fin m → ℝ} (hc : ∀ e, 0 ≤ c e)
    (P : Allocation n m) (hP : ∀ j, 1 ≤ bundleSum c (bundle P j))
    (hmms : (⨆ Q : Allocation n m, ⨅ j : Fin n, bundleSum c (bundle Q j)) = 1) :
    ∃ c' : Fin m → ℝ, (∀ e, 0 ≤ c' e ∧ c' e ≤ c e) ∧
      (∀ j, bundleSum c' (bundle P j) = 1) ∧
      (⨆ Q : Allocation n m, ⨅ j : Fin n, bundleSum c' (bundle Q j)) = 1 := by
  let c' : Fin m → ℝ := fun e => c e / bundleSum c (bundle P (P e))
  have hle_orig : ∀ e, 0 ≤ c' e ∧ c' e ≤ c e := fun e => by
    have hden := hP (P e)
    exact ⟨div_nonneg (hc e) (zero_le_one.trans hden),
      div_le_self (hc e) hden⟩
  have hP_eq : ∀ j, bundleSum c' (bundle P j) = 1 := fun j => by
    unfold bundleSum
    have hsum : ∑ e ∈ bundle P j, c' e = ∑ e ∈ bundle P j, c e / bundleSum c (bundle P j) :=
      Finset.sum_congr rfl fun e he => by
        have hPe : P e = j := (Finset.mem_filter.mp he).2
        dsimp only [c']
        rw [hPe]
    rw [hsum, ← Finset.sum_div]
    exact div_self (lt_of_lt_of_le zero_lt_one (hP j)).ne'
  refine ⟨c', hle_orig, hP_eq, le_antisymm ?_ ?_⟩
  · rw [← hmms]
    refine ciSup_le fun Q => ?_
    refine le_trans (le_ciInf fun j => ?_) (le_ciSup (f := fun A => ⨅ k, bundleSum c (bundle A k))
      (Finite.bddAbove_range _) Q)
    refine (ciInf_le (Finite.bddBelow_range _) j).trans ?_
    exact Finset.sum_le_sum fun e _ => (hle_orig e).2
  · refine le_trans ?_ (le_ciSup (f := fun A => ⨅ j, bundleSum c' (bundle A j))
      (Finite.bddAbove_range _) P)
    exact le_ciInf fun j => le_of_eq (hP_eq j).symm

/-- Nonincreasingly sorted valuation profile (per agent). -/
noncomputable def sortedVal {n m : ℕ} (v : Valuation n m) : Valuation n m :=
  fun i => v i ∘ Tuple.sortDesc (v i)

theorem sortedVal_antitone {n m : ℕ} (v : Valuation n m) (i : Fin n) :
    Antitone (sortedVal v i) :=
  Tuple.antitone_sortDesc (v i)

theorem sortedVal_nonneg {n m : ℕ} {v : Valuation n m} (hv : Nonneg v) :
    Nonneg (sortedVal v) :=
  fun i _k => hv i _

private theorem bundleValue_perm {n m : ℕ} (v : Valuation n m) (i : Fin n)
    (σ : Equiv.Perm (Fin m)) (A : Allocation n m) (j : Fin n) :
    bundleSum (v i ∘ σ) (bundle A j) = bundleSum (v i) (bundle (A ∘ σ.symm) j) := by
  unfold bundleSum bundle
  refine Finset.sum_bij (fun e _ => σ e) ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at he ⊢
    simpa using he
  · intro a _ b _ h; exact σ.injective h
  · intro e' he'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at he' ⊢
    exact ⟨σ.symm e', by simpa using he', σ.apply_symm_apply e'⟩
  · intro _ _; rfl

theorem sortedVal_choresMMS {n m : ℕ} [NeZero n] (v : Valuation n m) (i : Fin n) :
    choresMMS (sortedVal v) i = choresMMS v i := by
  let σ := Tuple.sortDesc (v i)
  apply le_antisymm
  · obtain ⟨P, hP⟩ := exists_choresMMS_partition v i
    refine (ciInf_le (Finite.bddBelow_range _) (P ∘ σ)).trans (ciSup_le fun j => ?_)
    dsimp only [bundleValue, sortedVal]
    rw [bundleValue_perm v i σ (P ∘ σ) j]
    have hcomp : (P ∘ σ) ∘ σ.symm = P := by ext e; simp
    rw [hcomp, ← hP]
    exact le_ciSup (f := fun k => bundleValue v i P k) (Finite.bddAbove_range _) j
  · obtain ⟨P, hP⟩ := exists_choresMMS_partition (sortedVal v) i
    refine (ciInf_le (Finite.bddBelow_range _) (P ∘ σ.symm)).trans (ciSup_le fun j => ?_)
    dsimp only [bundleValue, sortedVal] at hP ⊢
    rw [← bundleValue_perm v i σ P j, ← hP]
    exact le_ciSup (f := fun k => bundleValue (sortedVal v) i P k) (Finite.bddAbove_range _) j

theorem sortedVal_goodsMMS {n m : ℕ} [NeZero n] (v : Valuation n m) (i : Fin n) :
    goodsMMS (sortedVal v) i = goodsMMS v i := by
  let σ := Tuple.sortDesc (v i)
  apply le_antisymm
  · obtain ⟨P, hP⟩ := exists_goodsMMS_partition (sortedVal v) i
    refine le_trans ?_ (le_ciSup (f := fun A => ⨅ j, bundleValue v i A j)
      (Finite.bddAbove_range _) (P ∘ σ.symm))
    refine le_ciInf fun j => ?_
    dsimp only [bundleValue, sortedVal] at hP ⊢
    rw [← bundleValue_perm v i σ P j, ← hP]
    exact ciInf_le (Finite.bddBelow_range _) j
  · obtain ⟨P, hP⟩ := exists_goodsMMS_partition v i
    refine le_trans ?_ (le_ciSup (f := fun A => ⨅ j, bundleValue (sortedVal v) i A j)
      (Finite.bddAbove_range _) (P ∘ σ))
    refine le_ciInf fun j => ?_
    dsimp only [bundleValue, sortedVal]
    rw [bundleValue_perm v i σ (P ∘ σ) j]
    have hcomp : (P ∘ σ) ∘ σ.symm = P := by ext e; simp
    rw [hcomp, ← hP]
    exact ciInf_le (Finite.bddBelow_range _) j

/-- Greedy descending pullback for chores: any allocation on `sortedVal v` pulls back to an
    allocation `B` on `v` with `bundleValue v i B i ≤ bundleValue (sortedVal v) i A i`. -/
theorem chores_pullback {n m : ℕ} (v : Valuation n m) (A : Allocation n m) :
    ∃ B : Allocation n m, ∀ i : Fin n, bundleValue v i B i ≤ bundleValue (sortedVal v) i A i := by
  classical
  have hstep : ∀ t : ℕ, t ≤ m →
      ∃ (U : Finset (Fin m)) (B : Allocation n m) (φ : Fin m → Fin m),
        U.card = t ∧
        (∀ k : Fin m, m - t ≤ k.val → φ k ∈ U ∧ B (φ k) = A k ∧
          v (A k) (φ k) ≤ sortedVal v (A k) k) ∧
        (∀ k1 k2 : Fin m, m - t ≤ k1.val → m - t ≤ k2.val → φ k1 = φ k2 → k1 = k2) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨∅, A, id, rfl, ?_, ?_⟩
      · intro k hk; omega
      · intro k1 _ hk1; omega
    | succ t ih =>
      intro ht
      obtain ⟨U, B, φ, hcard, hprop, hinj⟩ := ih (Nat.le_of_succ_le ht)
      let k0 : Fin m := ⟨m - (t + 1), by omega⟩
      let i : Fin n := A k0
      let σ := Tuple.sortDesc (v i)
      let cand : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter fun j => k0.val ≤ j.val
      have hcand_card : cand.card = t + 1 := by
        have hbij : cand = (Finset.Ico (m - (t + 1)) m).attach.image
            (fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
          ext j
          simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
          constructor
          · intro hj
            exact ⟨j.val, ⟨by dsimp [k0] at hj; omega, j.isLt⟩, Fin.ext rfl⟩
          · rintro ⟨x, ⟨hx1, _⟩, rfl⟩
            exact hx1
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (Fin.mk.inj h)),
          Finset.card_attach, Nat.card_Ico]
        omega
      have himg_card : (cand.image σ).card = t + 1 := by
        rw [Finset.card_image_of_injective _ σ.injective, hcand_card]
      have hdiff_ne : (cand.image σ \ U).Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
        have := Finset.card_le_card hem
        omega
      obtain ⟨e0, he0_mem⟩ := hdiff_ne
      obtain ⟨he0_img, he0_notU⟩ := Finset.mem_sdiff.mp he0_mem
      obtain ⟨j0, hj0_cand, hj0_eq⟩ := Finset.mem_image.mp he0_img
      have hk0_le_j0 : k0 ≤ j0 := (Finset.mem_filter.mp hj0_cand).2
      have hv_le : v i e0 ≤ sortedVal v i k0 := by
        rw [← hj0_eq]
        exact sortedVal_antitone v i hk0_le_j0
      let U' := insert e0 U
      let B' := Function.update B e0 i
      let φ' := Function.update φ k0 e0
      refine ⟨U', B', φ', ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem he0_notU, hcard]
      · intro k hk
        by_cases hkeq : k = k0
        · subst hkeq
          simp only [U', B', φ', Function.update_self, Finset.mem_insert, true_or, true_and]
          exact ⟨rfl, hv_le⟩
        · have hk_gt : m - t ≤ k.val := by
            have : k.val ≠ k0.val := fun h => hkeq (Fin.ext h)
            dsimp [k0] at this
            omega
          obtain ⟨hmem, hB, hv⟩ := hprop k hk_gt
          have hφ_ne : φ k ≠ e0 := fun h => he0_notU (h ▸ hmem)
          refine ⟨?_, ?_, ?_⟩
          · simp only [φ', Function.update_of_ne hkeq]
            exact Finset.mem_insert_of_mem hmem
          · simp only [φ', B', Function.update_of_ne hkeq, Function.update_of_ne hφ_ne]
            exact hB
          · simp only [φ', Function.update_of_ne hkeq]
            exact hv
      · intro k1 k2 hk1 hk2 heq
        by_cases h1 : k1 = k0 <;> by_cases h2 : k2 = k0
        · exact h1.trans h2.symm
        · subst h1
          have hk2_gt : m - t ≤ k2.val := by
            have : k2.val ≠ k0.val := fun h => h2 (Fin.ext h)
            dsimp [k0] at this; omega
          have hmem2 := (hprop k2 hk2_gt).1
          simp only [φ', Function.update_self, Function.update_of_ne h2] at heq
          exact absurd (heq ▸ hmem2) he0_notU
        · subst h2
          have hk1_gt : m - t ≤ k1.val := by
            have : k1.val ≠ k0.val := fun h => h1 (Fin.ext h)
            dsimp [k0] at this; omega
          have hmem1 := (hprop k1 hk1_gt).1
          simp only [φ', Function.update_self, Function.update_of_ne h1] at heq
          exact absurd (heq.symm ▸ hmem1) he0_notU
        · have hk1_gt : m - t ≤ k1.val := by
            have : k1.val ≠ k0.val := fun h => h1 (Fin.ext h)
            dsimp [k0] at this; omega
          have hk2_gt : m - t ≤ k2.val := by
            have : k2.val ≠ k0.val := fun h => h2 (Fin.ext h)
            dsimp [k0] at this; omega
          simp only [φ', Function.update_of_ne h1, Function.update_of_ne h2] at heq
          exact hinj k1 k2 hk1_gt hk2_gt heq
  obtain ⟨_, B, φ, _, hprop, hinj⟩ := hstep m le_rfl
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨fun a b h => hinj a b (by simp) (by simp) h, rfl⟩
  refine ⟨B, fun i => ?_⟩
  dsimp only [bundleValue, bundleSum]
  have hbund : bundle B i = (bundle A i).image φ := by
    ext e
    simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hBe
      obtain ⟨k, rfl⟩ := hbij.2 e
      exact ⟨k, (hprop k (by simp)).2.1 ▸ hBe, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rw [(hprop k (by simp)).2.1]
      exact hk
  rw [hbund, Finset.sum_image (fun a _ b _ h => hbij.1 h)]
  refine Finset.sum_le_sum fun k hk => ?_
  have hAk : A k = i := (Finset.mem_filter.mp hk).2
  have hle := (hprop k (by simp)).2.2
  rwa [hAk] at hle

/-- Greedy ascending pullback for goods: any allocation on `sortedVal v` pulls back to an
    allocation `B` on `v` with `bundleValue (sortedVal v) i A i ≤ bundleValue v i B i`. -/
theorem goods_pullback {n m : ℕ} (v : Valuation n m) (A : Allocation n m) :
    ∃ B : Allocation n m, ∀ i : Fin n, bundleValue (sortedVal v) i A i ≤ bundleValue v i B i := by
  classical
  have hstep : ∀ t : ℕ, t ≤ m →
      ∃ (U : Finset (Fin m)) (B : Allocation n m) (φ : Fin m → Fin m),
        U.card = t ∧
        (∀ k : Fin m, k.val < t → φ k ∈ U ∧ B (φ k) = A k ∧
          sortedVal v (A k) k ≤ v (A k) (φ k)) ∧
        (∀ k1 k2 : Fin m, k1.val < t → k2.val < t → φ k1 = φ k2 → k1 = k2) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨∅, A, id, rfl, ?_, ?_⟩
      · intro k hk; omega
      · intro k1 _ hk1; omega
    | succ t ih =>
      intro ht
      obtain ⟨U, B, φ, hcard, hprop, hinj⟩ := ih (Nat.le_of_succ_le ht)
      let k0 : Fin m := ⟨t, by omega⟩
      let i : Fin n := A k0
      let σ := Tuple.sortDesc (v i)
      let cand : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter fun j => j.val ≤ k0.val
      have hcand_card : cand.card = t + 1 := by
        have hbij : cand = (Finset.range (t + 1)).attach.image
            (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) ht⟩) := by
          ext j
          simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hj
            exact ⟨j.val, by dsimp [k0] at hj; omega, Fin.ext rfl⟩
          · rintro ⟨x, hx, rfl⟩
            dsimp [k0]; omega
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (Fin.mk.inj h)),
          Finset.card_attach, Finset.card_range]
      have himg_card : (cand.image σ).card = t + 1 := by
        rw [Finset.card_image_of_injective _ σ.injective, hcand_card]
      have hdiff_ne : (cand.image σ \ U).Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
        have := Finset.card_le_card hem
        omega
      obtain ⟨e0, he0_mem⟩ := hdiff_ne
      obtain ⟨he0_img, he0_notU⟩ := Finset.mem_sdiff.mp he0_mem
      obtain ⟨j0, hj0_cand, hj0_eq⟩ := Finset.mem_image.mp he0_img
      have hj0_le_k0 : j0 ≤ k0 := (Finset.mem_filter.mp hj0_cand).2
      have hv_ge : sortedVal v i k0 ≤ v i e0 := by
        rw [← hj0_eq]
        exact sortedVal_antitone v i hj0_le_k0
      let U' := insert e0 U
      let B' := Function.update B e0 i
      let φ' := Function.update φ k0 e0
      refine ⟨U', B', φ', ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem he0_notU, hcard]
      · intro k hk
        by_cases hkeq : k = k0
        · subst hkeq
          simp only [U', B', φ', Function.update_self, Finset.mem_insert, true_or, true_and]
          exact ⟨rfl, hv_ge⟩
        · have hk_lt : k.val < t := by
            have : k.val ≠ k0.val := fun h => hkeq (Fin.ext h)
            dsimp [k0] at this; omega
          obtain ⟨hmem, hB, hv⟩ := hprop k hk_lt
          have hφ_ne : φ k ≠ e0 := fun h => he0_notU (h ▸ hmem)
          refine ⟨?_, ?_, ?_⟩
          · simp only [φ', Function.update_of_ne hkeq]
            exact Finset.mem_insert_of_mem hmem
          · simp only [φ', B', Function.update_of_ne hkeq, Function.update_of_ne hφ_ne]
            exact hB
          · simp only [φ', Function.update_of_ne hkeq]
            exact hv
      · intro k1 k2 hk1 hk2 heq
        by_cases h1 : k1 = k0 <;> by_cases h2 : k2 = k0
        · exact h1.trans h2.symm
        · subst h1
          have hk2_lt : k2.val < t := by
            have : k2.val ≠ k0.val := fun h => h2 (Fin.ext h)
            dsimp [k0] at this; omega
          have hmem2 := (hprop k2 hk2_lt).1
          simp only [φ', Function.update_self, Function.update_of_ne h2] at heq
          exact absurd (heq ▸ hmem2) he0_notU
        · subst h2
          have hk1_lt : k1.val < t := by
            have : k1.val ≠ k0.val := fun h => h1 (Fin.ext h)
            dsimp [k0] at this; omega
          have hmem1 := (hprop k1 hk1_lt).1
          simp only [φ', Function.update_self, Function.update_of_ne h1] at heq
          exact absurd (heq.symm ▸ hmem1) he0_notU
        · have hk1_lt : k1.val < t := by
            have : k1.val ≠ k0.val := fun h => h1 (Fin.ext h)
            dsimp [k0] at this; omega
          have hk2_lt : k2.val < t := by
            have : k2.val ≠ k0.val := fun h => h2 (Fin.ext h)
            dsimp [k0] at this; omega
          simp only [φ', Function.update_of_ne h1, Function.update_of_ne h2] at heq
          exact hinj k1 k2 hk1_lt hk2_lt heq
  obtain ⟨_, B, φ, _, hprop, hinj⟩ := hstep m le_rfl
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨fun a b h => hinj a b a.isLt b.isLt h, rfl⟩
  refine ⟨B, fun i => ?_⟩
  dsimp only [bundleValue, bundleSum]
  have hbund : bundle B i = (bundle A i).image φ := by
    ext e
    simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hBe
      obtain ⟨k, rfl⟩ := hbij.2 e
      exact ⟨k, (hprop k k.isLt).2.1 ▸ hBe, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rw [(hprop k k.isLt).2.1]
      exact hk
  rw [hbund, Finset.sum_image (fun a _ b _ h => hbij.1 h)]
  refine Finset.sum_le_sum fun k hk => ?_
  have hAk : A k = i := (Finset.mem_filter.mp hk).2
  have hge := (hprop k k.isLt).2.2
  rwa [hAk] at hge

/-- Full reduction for Section 5 (chores): if every sorted nonnegative profile where each
    positive row admits a nonempty uniform-`1` MMS partition has an `r`-acceptable allocation,
    then every nonnegative `(n, m)` profile (`n ≤ m`) has an `r`-acceptable allocation. -/
theorem ordered_uniform_reduction_chores {n m : ℕ} [NeZero n] (hnm : n ≤ m) {r : ℝ} (hr : 1 ≤ r)
    (hsorted : ∀ w : Valuation n m, Nonneg w → (∀ i, Antitone (w i)) →
      (∀ i, w i = 0 ∨ ∃ P : Allocation n m, (∀ j, (bundle P j).Nonempty) ∧
        (∀ j, bundleSum (w i) (bundle P j) = 1) ∧ choresMMS w i = 1) →
      ∃ A : Allocation n m, choresAcceptable w r A) :
    ∀ v : Valuation n m, Nonneg v → ∃ A : Allocation n m, choresAcceptable v r A := by
  classical
  intro v hv
  have hex_row : ∀ i : Fin n, ∃ c' : Fin m → ℝ,
      (∀ e, 0 ≤ c' e) ∧
      (∀ S, bundleSum c' S ≤ r → bundleSum (v i) S ≤ r * choresMMS v i) ∧
      (c' = 0 ∨ ∃ P : Allocation n m, (∀ j, (bundle P j).Nonempty) ∧
        (∀ j, bundleSum c' (bundle P j) = 1) ∧
        (⨅ Q : Allocation n m, ⨆ j : Fin n, bundleSum c' (bundle Q j)) = 1) := by
    intro i
    rcases eq_or_lt_of_le (choresMMS_nonneg hv i) with hm0 | hmpos
    · refine ⟨0, fun _ => le_rfl, fun S _ => ?_, Or.inl rfl⟩
      obtain ⟨P, hP⟩ := exists_choresMMS_partition v i
      have htot : ∑ e : Fin m, v i e = 0 := by
        rw [← sum_bundles (v i) P]
        refine Finset.sum_eq_zero fun j _ => le_antisymm ?_ (bundleSum_nonneg (hv i) _)
        calc bundleSum (v i) (bundle P j)
            ≤ ⨆ k, bundleValue v i P k :=
              le_ciSup (f := fun k => bundleValue v i P k) (Finite.bddAbove_range _) j
          _ = choresMMS v i := hP
          _ = 0 := hm0.symm
      have hzero : ∀ e, v i e = 0 := fun e =>
        le_antisymm (htot ▸ Finset.single_le_sum (fun x _ => hv i x) (Finset.mem_univ e)) (hv i e)
      rw [← hm0, mul_zero]
      exact le_of_eq (Finset.sum_eq_zero fun e _ => hzero e)
    · let c_sc : Fin m → ℝ := fun e => (choresMMS v i)⁻¹ * v i e
      have hsc_nn : ∀ e, 0 ≤ c_sc e := fun e => mul_nonneg (inv_nonneg.mpr hmpos.le) (hv i e)
      have hsc_mms : (⨅ Q : Allocation n m, ⨆ j : Fin n, bundleSum c_sc (bundle Q j)) = 1 := by
        have := scale_choresMMS (fun _ => (choresMMS v i)⁻¹) (fun _ => inv_nonneg.mpr hmpos.le) v i
        change (⨅ Q : Allocation n m, ⨆ j : Fin n, bundleSum c_sc (bundle Q j)) =
          (choresMMS v i)⁻¹ * choresMMS v i at this
        rw [this, inv_mul_cancel₀ hmpos.ne']
      obtain ⟨P0, hP0⟩ := exists_choresMMS_partition (fun _ => c_sc) i
      have hP0_le : ∀ j, bundleSum c_sc (bundle P0 j) ≤ 1 := fun j => by
        have hj := (le_ciSup (f := fun k => bundleValue (fun _ => c_sc) i P0 k)
          (Finite.bddAbove_range _) j).trans_eq hP0
        change bundleSum c_sc (bundle P0 j) ≤ choresMMS (fun _ => c_sc) i at hj
        change (⨅ Q : Allocation n m, ⨆ k : Fin n, bundleSum c_sc (bundle Q k)) = 1 at hsc_mms
        exact hj.trans_eq hsc_mms
      obtain ⟨P, hP_ne, hP_le⟩ := nonempty_chores_partition hnm hsc_nn hP0_le
      obtain ⟨c', hc_le, hc'_nn, hP_eq, hc'_mms⟩ := uniform_chores_row hsc_nn P hP_ne hP_le hsc_mms
      refine ⟨c', hc'_nn, fun S hS => ?_, Or.inr ⟨P, hP_ne, hP_eq, hc'_mms⟩⟩
      have h1 : bundleSum c_sc S ≤ bundleSum c' S := Finset.sum_le_sum fun e _ => hc_le e
      have h2 : bundleSum c_sc S = (choresMMS v i)⁻¹ * bundleSum (v i) S := by
        unfold bundleSum c_sc; rw [Finset.mul_sum]
      rw [h2] at h1
      have h3 : (choresMMS v i)⁻¹ * bundleSum (v i) S ≤ r := h1.trans hS
      calc bundleSum (v i) S = choresMMS v i * ((choresMMS v i)⁻¹ * bundleSum (v i) S) := by
            rw [← mul_assoc, mul_inv_cancel₀ hmpos.ne', one_mul]
        _ ≤ choresMMS v i * r := mul_le_mul_of_nonneg_left h3 hmpos.le
        _ = r * choresMMS v i := mul_comm _ _
  choose c' hc'_nn hacc_back hrow_kind using hex_row
  let w : Valuation n m := sortedVal c'
  have hw_nn : Nonneg w := sortedVal_nonneg hc'_nn
  have hw_anti : ∀ i, Antitone (w i) := sortedVal_antitone c'
  have hw_cond : ∀ i, w i = 0 ∨ ∃ P : Allocation n m, (∀ j, (bundle P j).Nonempty) ∧
      (∀ j, bundleSum (w i) (bundle P j) = 1) ∧ choresMMS w i = 1 := by
    intro i
    rcases hrow_kind i with hzero | ⟨P, hP_ne, hP_eq, hc'_mms⟩
    · left
      ext k
      dsimp only [w, sortedVal]
      rw [hzero]; rfl
    · right
      let σ := Tuple.sortDesc (c' i)
      refine ⟨P ∘ σ, ?_, ?_, ?_⟩
      · intro j
        obtain ⟨e, he⟩ := hP_ne j
        refine ⟨σ.symm e, ?_⟩
        simpa [bundle] using he
      · intro j
        dsimp only [w, sortedVal]
        rw [bundleValue_perm c' i σ (P ∘ σ) j]
        have hcomp : (P ∘ σ) ∘ σ.symm = P := by ext e; simp
        rw [hcomp]
        exact hP_eq j
      · dsimp only [w]
        rw [sortedVal_choresMMS]
        exact hc'_mms
  obtain ⟨A, hA⟩ := hsorted w hw_nn hw_anti hw_cond
  obtain ⟨B, hB⟩ := chores_pullback c' A
  refine ⟨B, fun i => ?_⟩
  have hAi := hA i
  rcases hw_cond i with hz | ⟨_, _, _, hm1⟩
  · have hc'0 : c' i = 0 := by
      ext e
      have := congrFun hz ((Tuple.sortDesc (c' i)).symm e)
      simpa [w, sortedVal] using this
    refine hacc_back i (bundle B i) ?_
    rw [hc'0]
    simp only [bundleSum, Pi.zero_apply, Finset.sum_const_zero]
    exact zero_le_one.trans hr
  · have hle : bundleValue c' i B i ≤ bundleValue w i A i := hB i
    rw [hm1, mul_one] at hAi
    exact hacc_back i (bundle B i) (hle.trans hAi)

/-- Full reduction for Section 5 (goods): if every sorted nonnegative profile where each
    positive row admits a uniform-`1` MMS partition has an `r`-acceptable allocation,
    then every nonnegative `(n, m)` profile has an `r`-acceptable allocation. -/
theorem ordered_uniform_reduction_goods {n m : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r)
    (hsorted : ∀ w : Valuation n m, Nonneg w → (∀ i, Antitone (w i)) →
      (∀ i, goodsMMS w i = 0 ∨ ∃ P : Allocation n m,
        (∀ j, bundleSum (w i) (bundle P j) = 1) ∧ goodsMMS w i = 1) →
      ∃ A : Allocation n m, goodsAcceptable w r A) :
    ∀ v : Valuation n m, Nonneg v → ∃ A : Allocation n m, goodsAcceptable v r A := by
  classical
  intro v hv
  have hex_row : ∀ i : Fin n, ∃ c' : Fin m → ℝ,
      (∀ e, 0 ≤ c' e) ∧
      (∀ S, 1 ≤ r * bundleSum c' S → goodsMMS v i ≤ r * bundleSum (v i) S) ∧
      ((goodsMMS v i = 0 ∧ goodsMMS (fun _ => c') i = 0) ∨ ∃ P : Allocation n m,
        (∀ j, bundleSum c' (bundle P j) = 1) ∧
        (⨆ Q : Allocation n m, ⨅ j : Fin n, bundleSum c' (bundle Q j)) = 1) := by
    intro i
    rcases eq_or_lt_of_le (goodsMMS_nonneg hv i) with hm0 | hmpos
    · refine ⟨0, fun _ => le_rfl, fun S _ => ?_, Or.inl ⟨hm0.symm, ?_⟩⟩
      · rw [← hm0]
        exact mul_nonneg hr.le (bundleSum_nonneg (hv i) _)
      · unfold goodsMMS bundleValue bundleSum
        simp
    · let c_sc : Fin m → ℝ := fun e => (goodsMMS v i)⁻¹ * v i e
      have hsc_nn : ∀ e, 0 ≤ c_sc e := fun e => mul_nonneg (inv_nonneg.mpr hmpos.le) (hv i e)
      have hsc_mms : (⨆ Q : Allocation n m, ⨅ j : Fin n, bundleSum c_sc (bundle Q j)) = 1 := by
        have := scale_goodsMMS (fun _ => (goodsMMS v i)⁻¹) (fun _ => inv_nonneg.mpr hmpos.le) v i
        change (⨆ Q : Allocation n m, ⨅ j : Fin n, bundleSum c_sc (bundle Q j)) =
          (goodsMMS v i)⁻¹ * goodsMMS v i at this
        rw [this, inv_mul_cancel₀ hmpos.ne']
      obtain ⟨P, hP⟩ := exists_goodsMMS_partition (fun _ => c_sc) i
      have hP_ge : ∀ j, 1 ≤ bundleSum c_sc (bundle P j) := fun j => by
        have hj := (ciInf_le (f := fun k => bundleValue (fun _ => c_sc) i P k)
          (Finite.bddBelow_range _) j).trans' hP.symm.le
        change goodsMMS (fun _ => c_sc) i ≤ bundleSum c_sc (bundle P j) at hj
        change (⨆ Q : Allocation n m, ⨅ k : Fin n, bundleSum c_sc (bundle Q k)) = 1 at hsc_mms
        exact hsc_mms.symm.trans_le hj
      obtain ⟨c', hc'_bounds, hP_eq, hc'_mms⟩ := uniform_goods_row hsc_nn P hP_ge hsc_mms
      refine ⟨c', fun e => (hc'_bounds e).1, fun S hS => ?_, Or.inr ⟨P, hP_eq, hc'_mms⟩⟩
      have h1 : bundleSum c' S ≤ bundleSum c_sc S := Finset.sum_le_sum fun e _ => (hc'_bounds e).2
      have h2 : bundleSum c_sc S = (goodsMMS v i)⁻¹ * bundleSum (v i) S := by
        unfold bundleSum c_sc; rw [Finset.mul_sum]
      rw [h2] at h1
      have h3 : 1 ≤ r * ((goodsMMS v i)⁻¹ * bundleSum (v i) S) :=
        hS.trans (mul_le_mul_of_nonneg_left h1 hr.le)
      calc goodsMMS v i = goodsMMS v i * 1 := (mul_one _).symm
        _ ≤ goodsMMS v i * (r * ((goodsMMS v i)⁻¹ * bundleSum (v i) S)) :=
            mul_le_mul_of_nonneg_left h3 hmpos.le
        _ = r * ((goodsMMS v i * (goodsMMS v i)⁻¹) * bundleSum (v i) S) := by ring
        _ = r * bundleSum (v i) S := by rw [mul_inv_cancel₀ hmpos.ne', one_mul]
  choose c' hc'_nn hacc_back hrow_kind using hex_row
  let w : Valuation n m := sortedVal c'
  have hw_nn : Nonneg w := sortedVal_nonneg hc'_nn
  have hw_anti : ∀ i, Antitone (w i) := sortedVal_antitone c'
  have hw_cond : ∀ i, goodsMMS w i = 0 ∨ ∃ P : Allocation n m,
      (∀ j, bundleSum (w i) (bundle P j) = 1) ∧ goodsMMS w i = 1 := by
    intro i
    rcases hrow_kind i with ⟨_, hz⟩ | ⟨P, hP_eq, hc'_mms⟩
    · left
      dsimp only [w]
      rw [sortedVal_goodsMMS]
      exact hz
    · right
      let σ := Tuple.sortDesc (c' i)
      refine ⟨P ∘ σ, ?_, ?_⟩
      · intro j
        dsimp only [w, sortedVal]
        rw [bundleValue_perm c' i σ (P ∘ σ) j]
        have hcomp : (P ∘ σ) ∘ σ.symm = P := by ext e; simp
        rw [hcomp]
        exact hP_eq j
      · dsimp only [w]
        rw [sortedVal_goodsMMS]
        exact hc'_mms
  obtain ⟨A, hA⟩ := hsorted w hw_nn hw_anti hw_cond
  obtain ⟨B, hB⟩ := goods_pullback c' A
  refine ⟨B, fun i => ?_⟩
  have hAi := hA i
  rcases hw_cond i with hz | ⟨_, _, hm1⟩
  · have h0 : goodsMMS c' i = 0 := by rw [← sortedVal_goodsMMS c' i]; exact hz
    rcases hrow_kind i with ⟨hm0, _⟩ | ⟨P, hP_eq, hc'_mms⟩
    · dsimp only [bundleValue]
      rw [hm0]
      exact mul_nonneg hr.le (bundleSum_nonneg (hv i) _)
    · change goodsMMS (fun _ => c' i) i = 1 at hc'_mms
      change goodsMMS (fun _ => c' i) i = 0 at h0
      rw [hc'_mms] at h0
      exact absurd h0 one_ne_zero
  · have hle : bundleValue w i A i ≤ bundleValue c' i B i := hB i
    rw [hm1] at hAi
    have hr1 : 1 ≤ r * bundleSum (c' i) (bundle B i) :=
      hAi.trans (mul_le_mul_of_nonneg_left hle hr.le)
    exact hacc_back i (bundle B i) hr1

end CompMMS.OrderedReduction

/-! ### Proposition 2: Finite Item Reduction (`sup_m D_{n,m} = D_{n, n^{2n}}` for Chores) -/

namespace CompMMS.FiniteSizeReduction

open CompMMS CompMMS.OrderedReduction

def GlobalChoresDistortionAtMost (n m : ℕ) [NeZero n] (D : ℝ) : Prop :=
  ∀ R : Ranking n m, Realizable R → ∃ A : Allocation n m, ClassChoresDistortionAtMost R A D

theorem global_chores_distortion_mono {n m m' : ℕ} [NeZero n] (hm : m ≤ m') (D : ℝ)
    (hup : GlobalChoresDistortionAtMost n m' D) :
    GlobalChoresDistortionAtMost n m D := by
  intro R hR
  obtain ⟨v0, hv0_nn, hv0_eq⟩ := hR
  let R' : Ranking n m' := inducesRanking (zeroPad hm v0)
  have hR'_real : Realizable R' := ⟨zeroPad hm v0, zeroPad_nonneg hv0_nn, rfl⟩
  obtain ⟨A', hA'⟩ := hup R' hR'_real
  refine ⟨restrictAlloc hm A', fun v hv => ?_⟩
  have hv' : zeroPad hm v ∈ CompatClass R' := by
    refine ⟨zeroPad_nonneg hv.1, ?_⟩
    ext i S T
    have hv_same : SameRanking v v0 := hv.2.trans hv0_eq.symm
    have hiff := (sameRanking_iff v v0).mp hv_same i (restrictSubset hm S) (restrictSubset hm T)
    dsimp only [R', inducesRanking]
    simp_rw [bundleSum_zeroPad]
    exact hiff
  have hloss' := hA' (zeroPad hm v) hv'
  have ha_eq : choresAlphaOpt (zeroPad hm v) = choresAlphaOpt v := by
    apply le_antisymm
    · obtain ⟨P, hP⟩ := exists_choresAlphaOpt v
      refine (ciInf_le (Finite.bddBelow_range _) (extendAlloc hm P)).trans ?_
      rw [← hP]
      unfold choresLoss
      refine ciSup_le fun i => le_trans ?_ (le_ciSup (f := fun k => choresBundleLoss (v k)
        (choresMMS v k) (bundle P k)) (Finite.bddAbove_range _) i)
      unfold choresBundleLoss
      rw [bundleSum_zeroPad, restrictSubset_extendAlloc, zeroPad_choresMMS]
    · obtain ⟨P', hP'⟩ := exists_choresAlphaOpt (zeroPad hm v)
      refine (ciInf_le (Finite.bddBelow_range _) (restrictAlloc hm P')).trans ?_
      rw [← hP']
      unfold choresLoss
      refine ciSup_le fun i => le_trans ?_ (le_ciSup (f := fun k => choresBundleLoss (zeroPad hm v k)
        (choresMMS (zeroPad hm v) k) (bundle P' k)) (Finite.bddAbove_range _) i)
      unfold choresBundleLoss
      rw [bundleSum_zeroPad, restrictSubset_bundle_restrictAlloc, zeroPad_choresMMS]
  have hloss_le : choresLoss (restrictAlloc hm A') v ≤ choresLoss A' (zeroPad hm v) := by
    unfold choresLoss
    refine ciSup_le fun i => le_trans ?_ (le_ciSup (f := fun k => choresBundleLoss (zeroPad hm v k)
      (choresMMS (zeroPad hm v) k) (bundle A' k)) (Finite.bddAbove_range _) i)
    unfold choresBundleLoss
    rw [bundleSum_zeroPad, restrictSubset_bundle_restrictAlloc, zeroPad_choresMMS]
  rw [ha_eq] at hloss'
  exact hloss_le.trans hloss'

theorem finite_size_reduction_chores {n : ℕ} [NeZero n] (D : ℝ) (hD : 1 ≤ D)
    (hN : GlobalChoresDistortionAtMost n (n ^ (2 * n)) D) :
    ∀ m ≥ 1, GlobalChoresDistortionAtMost n m D := by
  classical
  intro m _hm R hR
  obtain ⟨v0, hv0_nn, hv0_eq⟩ := hR
  by_contra hno
  let seg (v : Valuation n m) (i : Fin n) : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun S => bundleSum (v i) S ≤ D * choresAlphaOpt v * choresMMS v i
  have hchain : ∀ i (u v : Valuation n m), u ∈ CompatClass R → v ∈ CompatClass R →
      seg u i ⊆ seg v i ∨ seg v i ⊆ seg u i := by
    intro i u v hu hv
    have huv : SameRanking u v := hu.2.trans hv.2.symm
    have hiff := (sameRanking_iff u v).mp huv i
    by_cases h : ∀ S ∈ seg u i, S ∈ seg v i
    · exact Or.inl h
    · right
      push Not at h
      obtain ⟨S0, hS0u, hS0v⟩ := h
      intro T hTv
      simp only [seg, Finset.mem_filter, Finset.mem_univ, true_and] at hS0u hS0v hTv ⊢
      have hTltS0 : bundleSum (v i) T < bundleSum (v i) S0 := lt_of_le_of_lt hTv (lt_of_not_ge hS0v)
      have hTu_le : bundleSum (u i) T ≤ bundleSum (u i) S0 := (hiff T S0).mpr hTltS0.le
      exact hTu_le.trans hS0u
  let segs (i : Fin n) : Finset (Finset (Finset (Fin m))) :=
    (Finset.univ : Finset (Finset (Finset (Fin m)))).filter fun C =>
      ∃ v ∈ CompatClass R, seg v i = C
  have hsegs_ne : ∀ i, (segs i).Nonempty := fun i =>
    ⟨seg v0 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v0, ⟨hv0_nn, hv0_eq⟩, rfl⟩⟩
  have hex_min : ∀ i, ∃ J ∈ CompatClass R, ∀ v ∈ CompatClass R, seg J i ⊆ seg v i := by
    intro i
    obtain ⟨Cmin, hCmin_mem, hCmin_card⟩ := Finset.exists_min_image (segs i) Finset.card (hsegs_ne i)
    obtain ⟨J, hJ_mem, hJ_eq⟩ := (Finset.mem_filter.mp hCmin_mem).2
    refine ⟨J, hJ_mem, fun v hv => ?_⟩
    rcases hchain i J v hJ_mem hv with hsub | hsub
    · exact hsub
    · have hv_mem : seg v i ∈ segs i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, rfl⟩
      have hle_card := hCmin_card (seg v i) hv_mem
      rw [← hJ_eq] at hle_card
      exact (Finset.eq_of_subset_of_card_le hsub hle_card).symm.subset
  choose J hJ_mem hJ_min using hex_min
  have hJ_fail : ∀ A : Allocation n m, ∃ i, D * choresAlphaOpt (J i) < choresLoss A (J i) := by
    intro A
    by_contra! hok
    apply hno
    refine ⟨A, fun v hv => ?_⟩
    have hD_opt_v : 1 ≤ D * choresAlphaOpt v :=
      (mul_one (1 : ℝ)).symm.le.trans (mul_le_mul hD (one_le_choresAlphaOpt v) zero_le_one (zero_le_one.trans hD))
    refine (choresLoss_le_iff hv.1 hD_opt_v A).mpr fun i => ?_
    have hD_opt_Ji : 1 ≤ D * choresAlphaOpt (J i) :=
      (mul_one (1 : ℝ)).symm.le.trans (mul_le_mul hD (one_le_choresAlphaOpt (J i)) zero_le_one (zero_le_one.trans hD))
    have hJi_acc : bundleSum (J i i) (bundle A i) ≤ D * choresAlphaOpt (J i) * choresMMS (J i) i :=
      (choresLoss_le_iff (hJ_mem i).1 hD_opt_Ji A).mp (hok i) i
    have hmem : bundle A i ∈ seg (J i) i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJi_acc⟩
    exact (Finset.mem_filter.mp (hJ_min i v hv hmem)).2
  have hex_P : ∀ i, ∃ P : Allocation n m, ∀ j, bundleValue (J i) i P j ≤ choresMMS (J i) i := by
    intro i
    obtain ⟨P, hP⟩ := exists_choresMMS_partition (J i) i
    refine ⟨P, fun j => ?_⟩
    rw [← hP]
    exact le_ciSup (f := fun k => bundleValue (J i) i P k) (Finite.bddAbove_range _) j
  choose P hP using hex_P
  have hex_Aopt : ∀ i, ∃ Aopt : Allocation n m, choresLoss Aopt (J i) = choresAlphaOpt (J i) :=
    fun i => exists_choresAlphaOpt (J i)
  choose Aopt hAopt using hex_Aopt
  let TupleTy := Fin n → Fin n × Fin n
  have hcard_ty : Fintype.card TupleTy = n ^ (2 * n) := by
    simp [TupleTy, Fintype.card_prod, Fintype.card_fin, two_mul, pow_add, ← mul_pow]
  let φ : Fin m → TupleTy := fun e i => (P i e, Aopt i e)
  let equivTy : TupleTy ≃ Fin (n ^ (2 * n)) := Fintype.equivFinOfCardEq hcard_ty
  let ψ : Fin m → Fin (n ^ (2 * n)) := equivTy ∘ φ
  let collapse (c : Fin n → Fin m → ℝ) : Fin n → Fin (n ^ (2 * n)) → ℝ :=
    fun i idx => ∑ e ∈ Finset.univ.filter (fun e => ψ e = idx), c i e
  let J' : Fin n → Valuation n (n ^ (2 * n)) := fun i => collapse (J i)
  let R' : Ranking n (n ^ (2 * n)) := inducesRanking (J' 0)
  have hR'_real : Realizable R' :=
    ⟨J' 0, fun i idx => Finset.sum_nonneg fun e _ => (hJ_mem 0).1 i e, rfl⟩
  obtain ⟨A', hA'⟩ := hN R' hR'_real
  have hsum_collapse : ∀ (c : Fin n → Fin m → ℝ) (i : Fin n) (S : Finset (Fin (n ^ (2 * n)))),
      bundleSum (collapse c i) S = bundleSum (c i) (Finset.univ.filter fun e => ψ e ∈ S) := by
    intro c i S
    unfold bundleSum collapse
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨idx, hS, rfl⟩; exact hS
      · intro he; exact ⟨ψ e, he, rfl⟩
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro e hx hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact hxy (hx.symm.trans hy)
  let A : Allocation n m := A' ∘ ψ
  obtain ⟨i0, hi0⟩ := hJ_fail A
  have hJ'i0_mem : J' i0 ∈ CompatClass R' := by
    refine ⟨fun i idx => Finset.sum_nonneg fun e _ => (hJ_mem i0).1 i e, ?_⟩
    ext i S T
    dsimp only [R', inducesRanking, J']
    rw [hsum_collapse, hsum_collapse, hsum_collapse, hsum_collapse]
    have hsame := (sameRanking_iff (J i0) (J 0)).mp ((hJ_mem i0).2.trans (hJ_mem 0).2.symm) i
    exact hsame _ _
  have hbundle_factor : ∀ (Q' : Allocation n (n ^ (2 * n))) (j : Fin n),
      (Finset.univ.filter fun e => ψ e ∈ bundle Q' j) = bundle (Q' ∘ ψ) j := by
    intro Q' j; ext e; simp [bundle]
  have hmms_eq : ∀ i, choresMMS (J' i0) i = choresMMS (J i0) i := by
    intro i
    apply le_antisymm
    · obtain ⟨Q', hQ'⟩ : ∃ Q' : Allocation n (n ^ (2 * n)), Q' ∘ ψ = P i := by
        refine ⟨fun idx => if h : ∃ e, ψ e = idx then P i (Classical.choose h) else 0, ?_⟩
        funext e
        have hex : ∃ e', ψ e' = ψ e := ⟨e, rfl⟩
        dsimp only [Function.comp_apply]
        simp only [hex, ↓reduceDIte]
        have hφ : (P i (Classical.choose hex), Aopt i (Classical.choose hex)) =
            (P i e, Aopt i e) := congrFun (equivTy.injective (Classical.choose_spec hex)) i
        exact (Prod.ext_iff.mp hφ).1
      refine (ciInf_le (Finite.bddBelow_range _) Q').trans (ciSup_le fun j => ?_)
      dsimp only [bundleValue, J']
      rw [hsum_collapse, hbundle_factor, hQ']
      have hsame : SameRanking (J i) (J i0) := (hJ_mem i).2.trans (hJ_mem i0).2.symm
      exact (observation_4_13_chores hsame i (bundle (P i) j)).mp (hP i j)
    · refine le_ciInf fun Q' => ?_
      refine (ciInf_le (Finite.bddBelow_range _) (Q' ∘ ψ)).trans (ciSup_le fun j => ?_)
      dsimp only [bundleValue, J']
      rw [← hbundle_factor Q' j, ← hsum_collapse]
      exact le_ciSup (f := fun k => bundleValue (J' i0) i Q' k) (Finite.bddAbove_range _) j
  have hAopt_factor : ∃ Aopt' : Allocation n (n ^ (2 * n)), Aopt' ∘ ψ = Aopt i0 := by
    refine ⟨fun idx => if h : ∃ e, ψ e = idx then Aopt i0 (Classical.choose h) else 0, ?_⟩
    funext e
    have hex : ∃ e', ψ e' = ψ e := ⟨e, rfl⟩
    dsimp only [Function.comp_apply]
    simp only [hex, ↓reduceDIte]
    have hφ : (P i0 (Classical.choose hex), Aopt i0 (Classical.choose hex)) =
        (P i0 e, Aopt i0 e) := congrFun (equivTy.injective (Classical.choose_spec hex)) i0
    exact (Prod.ext_iff.mp hφ).2
  have haopt_eq : choresAlphaOpt (J' i0) = choresAlphaOpt (J i0) := by
    apply le_antisymm
    · obtain ⟨Aopt', hAopt'⟩ := hAopt_factor
      refine (ciInf_le (Finite.bddBelow_range _) Aopt').trans ?_
      rw [← hAopt i0]
      unfold choresLoss
      refine ciSup_le fun i => le_trans ?_ (le_ciSup (f := fun k => choresBundleLoss (J i0 k)
        (choresMMS (J i0) k) (bundle (Aopt i0) k)) (Finite.bddAbove_range _) i)
      unfold choresBundleLoss
      dsimp only [J']
      rw [hsum_collapse, hbundle_factor, hAopt', hmms_eq i]
    · obtain ⟨Q', hQ'⟩ := exists_choresAlphaOpt (J' i0)
      refine (ciInf_le (Finite.bddBelow_range _) (Q' ∘ ψ)).trans ?_
      rw [← hQ']
      unfold choresLoss
      refine ciSup_le fun i => le_trans ?_ (le_ciSup (f := fun k => choresBundleLoss (J' i0 k)
        (choresMMS (J' i0) k) (bundle Q' k)) (Finite.bddAbove_range _) i)
      unfold choresBundleLoss
      dsimp only [J']
      rw [← hbundle_factor Q' i, ← hsum_collapse, hmms_eq i]
  have hloss_eq : choresLoss A (J i0) = choresLoss A' (J' i0) := by
    unfold choresLoss
    refine iSup_congr fun i => ?_
    unfold choresBundleLoss
    dsimp only [J', A]
    rw [← hbundle_factor A' i, ← hsum_collapse, hmms_eq i]
  have hbound := hA' (J' i0) hJ'i0_mem
  rw [← hloss_eq, haopt_eq] at hbound
  exact absurd hbound (not_le_of_gt hi0)

theorem finite_size_reduction_iff {n : ℕ} [NeZero n] (D : ℝ) (hD : 1 ≤ D) :
    GlobalChoresDistortionAtMost n (n ^ (2 * n)) D ↔
      ∀ m ≥ 1, GlobalChoresDistortionAtMost n m D := by
  constructor
  · exact finite_size_reduction_chores D hD
  · intro h
    have hpow : 1 ≤ n ^ (2 * n) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (NeZero.ne n))
    exact h (n ^ (2 * n)) hpow

end CompMMS.FiniteSizeReduction

/-! ## Section 6: Deterministic Comparison-Tree Query Complexity for EF1 and PROP1 -/

namespace CompMMS.QueryComplexity

open CompMMS

/-- Chore EF1: every agent with a nonempty bundle can drop one item to match every other bundle. -/
def EF1Chores {n m : ℕ} (v : Valuation n m) (A : Allocation n m) : Prop :=
  ∀ i j : Fin n, (bundle A i).Nonempty →
    ∃ e ∈ bundle A i, bundleSum (v i) ((bundle A i).erase e) ≤ bundleSum (v i) (bundle A j)

/-- Chore PROP1: every agent with a nonempty bundle can drop one item to reach at most `1/n` of total cost. -/
def PROP1Chores {n m : ℕ} (v : Valuation n m) (A : Allocation n m) : Prop :=
  ∀ i : Fin n, (bundle A i).Nonempty →
    ∃ e ∈ bundle A i, (n : ℝ) * bundleSum (v i) ((bundle A i).erase e) ≤ ∑ e' : Fin m, v i e'

theorem ef1_implies_prop1 {n m : ℕ} (v : Valuation n m) (A : Allocation n m)
    (hef1 : EF1Chores v A) : PROP1Chores v A := by
  intro i hne
  obtain ⟨e, he_mem, he_max⟩ := Finset.exists_max_image (bundle A i) (v i) hne
  refine ⟨e, he_mem, ?_⟩
  have hle_j : ∀ j : Fin n, bundleSum (v i) ((bundle A i).erase e) ≤ bundleSum (v i) (bundle A j) := by
    intro j
    obtain ⟨ej, hej_mem, hej_le⟩ := hef1 i j hne
    have hsub_eq : ∀ x ∈ bundle A i, bundleSum (v i) ((bundle A i).erase x) =
        bundleSum (v i) (bundle A i) - v i x := fun x hx => by
      unfold bundleSum
      have := Finset.sum_erase_add (bundle A i) (v i) hx
      linarith
    rw [hsub_eq e he_mem]
    rw [hsub_eq ej hej_mem] at hej_le
    have hve : v i ej ≤ v i e := he_max ej hej_mem
    linarith
  calc (n : ℝ) * bundleSum (v i) ((bundle A i).erase e)
      = ∑ _j : Fin n, bundleSum (v i) ((bundle A i).erase e) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j : Fin n, bundleSum (v i) (bundle A j) := Finset.sum_le_sum fun j _ => hle_j j
    _ = ∑ e' : Fin m, v i e' := sum_bundles (v i) A

/-- Deterministic comparison query tree over bundle-comparison queries `c_i(X) ≤ c_i(Y)`. -/
inductive CompTree (n m : ℕ) where
  | leaf : Allocation n m → CompTree n m
  | query : Fin n → Finset (Fin m) → Finset (Fin m) →
      CompTree n m → CompTree n m → CompTree n m

def CompTree.depth {n m : ℕ} : CompTree n m → ℕ
  | .leaf _ => 0
  | .query _ _ _ l r => 1 + max l.depth r.depth

noncomputable def CompTree.eval {n m : ℕ} (v : Valuation n m) : CompTree n m → Allocation n m
  | .leaf A => A
  | .query i X Y l r => if bundleSum (v i) X ≤ bundleSum (v i) Y then l.eval v else r.eval v

def CompTree.leaves {n m : ℕ} : CompTree n m → List (Allocation n m)
  | .leaf A => [A]
  | .query _ _ _ l r => l.leaves ++ r.leaves

theorem CompTree.eval_mem_leaves {n m : ℕ} (v : Valuation n m) (T : CompTree n m) :
    T.eval v ∈ T.leaves := by
  induction T with
  | leaf A => simp [CompTree.eval, CompTree.leaves]
  | query i X Y l r ihl ihr =>
    simp only [CompTree.eval, CompTree.leaves, List.mem_append]
    split_ifs
    · exact Or.inl ihl
    · exact Or.inr ihr

theorem CompTree.leaves_length_le {n m : ℕ} (T : CompTree n m) :
    T.leaves.length ≤ 2 ^ T.depth := by
  induction T with
  | leaf A => simp [CompTree.leaves, CompTree.depth]
  | query i X Y l r ihl ihr =>
    simp only [CompTree.leaves, CompTree.depth, List.length_append]
    have h1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    rw [add_comm 1 _, Nat.pow_succ']
    omega

/-! ### Two-Agent EF1/PROP1 Algorithm (`⌈log₂ m⌉ + 2` comparisons) -/

def prefixSet (m k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun e => e.val < k

def suffixSet (m k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun e => k ≤ e.val

private def swapAlloc2 {m : ℕ} (A : Allocation 2 m) : Allocation 2 m :=
  fun e => if A e = 0 then 1 else 0

private def cutBaseTree (m k : ℕ) : CompTree 2 m :=
  let L := prefixSet m (k - 1)
  let H := suffixSet m k
  let B_le : Allocation 2 m := fun e => if e.val < k then 0 else 1
  let B_gt : Allocation 2 m := fun e => if e.val < k - 1 then 0 else 1
  .query 0 L H
    (.query 1 (bundle B_le 0) (bundle B_le 1) (.leaf (swapAlloc2 B_le)) (.leaf B_le))
    (.query 1 (bundle B_gt 0) (bundle B_gt 1) (.leaf (swapAlloc2 B_gt)) (.leaf B_gt))

private def bsCutTree (m : ℕ) : ℕ → ℕ → ℕ → CompTree 2 m
  | 0, lo, _ => cutBaseTree m lo
  | d + 1, lo, hi =>
    if hi ≤ lo then cutBaseTree m lo
    else
      let mid := (lo + hi) / 2
      .query 0 (suffixSet m mid) (prefixSet m mid)
        (bsCutTree m d lo mid)
        (bsCutTree m d (mid + 1) hi)

def twoAgentEF1Tree (m : ℕ) : CompTree 2 m :=
  if hm : m = 0 then .leaf (fun e => Fin.elim0 (hm ▸ e))
  else bsCutTree m (Nat.clog 2 m) 1 m

private theorem cutBaseTree_depth (m k : ℕ) : (cutBaseTree m k).depth = 2 := by
  simp [cutBaseTree, CompTree.depth]

private theorem bsCutTree_depth (m d lo hi : ℕ) :
    (bsCutTree m d lo hi).depth ≤ d + 2 := by
  induction d generalizing lo hi with
  | zero =>
    simp [bsCutTree, cutBaseTree_depth]
  | succ d ih =>
    unfold bsCutTree
    split_ifs
    · rw [cutBaseTree_depth]; omega
    · simp only [CompTree.depth]
      have h1 := ih lo ((lo + hi) / 2)
      have h2 := ih ((lo + hi) / 2 + 1) hi
      omega

theorem twoAgentEF1Tree_depth (m : ℕ) :
    (twoAgentEF1Tree m).depth ≤ Nat.clog 2 m + 2 := by
  unfold twoAgentEF1Tree
  split_ifs
  · simp [CompTree.depth]
  · exact bsCutTree_depth m (Nat.clog 2 m) 1 m

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private theorem bundle_swapAlloc2_zero {m : ℕ} (A : Allocation 2 m) :
    bundle (swapAlloc2 A) 0 = bundle A 1 := by
  ext e
  simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and, swapAlloc2]
  rcases fin2_cases (A e) with h | h <;> simp [h]

private theorem bundle_swapAlloc2_one {m : ℕ} (A : Allocation 2 m) :
    bundle (swapAlloc2 A) 1 = bundle A 0 := by
  ext e
  simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and, swapAlloc2]
  rcases fin2_cases (A e) with h | h <;> simp [h]

private theorem cutBaseTree_correct {m k : ℕ} (_hm : 1 ≤ m) (hk1 : 1 ≤ k) (_hkm : k ≤ m)
    {v : Valuation 2 m} (hv : Nonneg v)
    (hk_pass : bundleSum (v 0) (suffixSet m k) ≤ bundleSum (v 0) (prefixSet m k))
    (hk_first : k = 1 ∨ bundleSum (v 0) (prefixSet m (k - 1)) < bundleSum (v 0) (suffixSet m (k - 1))) :
    EF1Chores v (CompTree.eval v (cutBaseTree m k)) := by
  let L := prefixSet m (k - 1)
  let H := suffixSet m k
  let e_piv : Fin m := ⟨k - 1, by omega⟩
  have he_notL : e_piv ∉ L := by simp [L, prefixSet, e_piv]
  have he_notH : e_piv ∉ H := by simp [H, suffixSet, e_piv]; omega
  have hpref_eq : prefixSet m k = insert e_piv L := by
    ext e
    simp only [prefixSet, L, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, e_piv, Fin.ext_iff]
    omega
  have hsuff_eq : suffixSet m (k - 1) = insert e_piv H := by
    ext e
    simp only [suffixSet, H, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, e_piv, Fin.ext_iff]
    omega
  have hsum_pref : bundleSum (v 0) (prefixSet m k) = v 0 e_piv + bundleSum (v 0) L := by
    unfold bundleSum; rw [hpref_eq, Finset.sum_insert he_notL]
  have hsum_suff_prev : bundleSum (v 0) (suffixSet m (k - 1)) = v 0 e_piv + bundleSum (v 0) H := by
    unfold bundleSum; rw [hsuff_eq, Finset.sum_insert he_notH]
  have hL_le : bundleSum (v 0) L ≤ v 0 e_piv + bundleSum (v 0) H := by
    rcases hk_first with rfl | hlt
    · have hL_emp : L = ∅ := by ext e; simp [L, prefixSet]
      rw [hL_emp]
      unfold bundleSum
      rw [Finset.sum_empty]
      exact add_nonneg (hv 0 e_piv) (bundleSum_nonneg (hv 0) H)
    · rw [hsum_suff_prev] at hlt
      exact hlt.le
  have hH_le : bundleSum (v 0) H ≤ v 0 e_piv + bundleSum (v 0) L := by
    rw [hsum_pref] at hk_pass
    exact hk_pass
  let B_le : Allocation 2 m := fun e => if e.val < k then 0 else 1
  let B_gt : Allocation 2 m := fun e => if e.val < k - 1 then 0 else 1
  have hBle0 : bundle B_le 0 = insert e_piv L := by
    ext e
    simp only [B_le, bundle, L, prefixSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and, e_piv, Fin.ext_iff]
    by_cases h : e.val < k <;> simp [h] <;> omega
  have hBle1 : bundle B_le 1 = H := by
    ext e
    simp only [B_le, bundle, H, suffixSet, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : e.val < k <;> simp [h]; omega
  have hBgt0 : bundle B_gt 0 = L := by
    ext e
    simp only [B_gt, bundle, L, prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : e.val < k - 1 <;> simp [h]
  have hBgt1 : bundle B_gt 1 = insert e_piv H := by
    ext e
    simp only [B_gt, bundle, H, suffixSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and, e_piv, Fin.ext_iff]
    by_cases h : e.val < k - 1 <;> simp [h] <;> omega
  have hfinish : ∀ (B : Allocation 2 m),
      (bundleSum (v 0) (bundle B 0) ≤ bundleSum (v 0) (bundle B 1) ∨
        ∃ e ∈ bundle B 0, bundleSum (v 0) ((bundle B 0).erase e) ≤ bundleSum (v 0) (bundle B 1)) →
      (bundleSum (v 0) (bundle B 1) ≤ bundleSum (v 0) (bundle B 0) ∨
        ∃ e ∈ bundle B 1, bundleSum (v 0) ((bundle B 1).erase e) ≤ bundleSum (v 0) (bundle B 0)) →
      EF1Chores v (if bundleSum (v 1) (bundle B 0) ≤ bundleSum (v 1) (bundle B 1)
        then swapAlloc2 B else B) := by
    intro B h00 h01
    have hdrop0 : ∀ S : Finset (Fin m), ∀ e ∈ S, bundleSum (v 0) (S.erase e) ≤ bundleSum (v 0) S := by
      intro S e _
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset e S) fun x _ _ => hv 0 x
    split_ifs with hc1
    · intro i j hne
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · obtain ⟨e, he⟩ := hne; exact ⟨e, he, hdrop0 _ e he⟩
      · rw [bundle_swapAlloc2_zero] at hne ⊢
        rw [bundle_swapAlloc2_one]
        rcases h01 with hle | hex
        · obtain ⟨e, he⟩ := hne; exact ⟨e, he, (hdrop0 _ e he).trans hle⟩
        · exact hex
      · rw [bundle_swapAlloc2_one] at hne ⊢
        rw [bundle_swapAlloc2_zero]
        obtain ⟨e, he⟩ := hne; exact ⟨e, he, (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset e _) fun x _ _ => hv 1 x).trans hc1⟩
      · obtain ⟨e, he⟩ := hne
        exact ⟨e, he, Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset e _)
          fun x _ _ => hv 1 x⟩
    · intro i j hne
      have hc1_gt : bundleSum (v 1) (bundle B 1) ≤ bundleSum (v 1) (bundle B 0) := (lt_of_not_ge hc1).le
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · obtain ⟨e, he⟩ := hne; exact ⟨e, he, hdrop0 _ e he⟩
      · rcases h00 with hle | hex
        · obtain ⟨e, he⟩ := hne; exact ⟨e, he, (hdrop0 _ e he).trans hle⟩
        · exact hex
      · obtain ⟨e, he⟩ := hne; exact ⟨e, he, (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset e _) fun x _ _ => hv 1 x).trans hc1_gt⟩
      · obtain ⟨e, he⟩ := hne
        exact ⟨e, he, Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset e _)
          fun x _ _ => hv 1 x⟩
  dsimp only [cutBaseTree, CompTree.eval]
  by_cases hcL : bundleSum (v 0) L ≤ bundleSum (v 0) H
  · have hcL' : bundleSum (v 0) (prefixSet m (k - 1)) ≤ bundleSum (v 0) (suffixSet m k) := hcL
    simp only [hcL', ↓reduceIte]
    refine hfinish B_le ?_ ?_
    · right
      refine ⟨e_piv, ?_, ?_⟩
      · rw [hBle0]; exact Finset.mem_insert_self _ _
      · rw [hBle0, hBle1, Finset.erase_insert he_notL]
        exact hcL
    · left
      rw [hBle0, hBle1]
      exact hH_le.trans (by unfold bundleSum; rw [Finset.sum_insert he_notL, add_comm])
  · have hcL' : ¬ (bundleSum (v 0) (prefixSet m (k - 1)) ≤ bundleSum (v 0) (suffixSet m k)) := hcL
    simp only [hcL', ↓reduceIte]
    have hH_lt_L : bundleSum (v 0) H ≤ bundleSum (v 0) L := (lt_of_not_ge hcL).le
    refine hfinish B_gt ?_ ?_
    · left
      rw [hBgt0, hBgt1]
      exact hL_le.trans (by unfold bundleSum; rw [Finset.sum_insert he_notH, add_comm])
    · right
      refine ⟨e_piv, ?_, ?_⟩
      · rw [hBgt1]; exact Finset.mem_insert_self _ _
      · rw [hBgt0, hBgt1, Finset.erase_insert he_notH]
        exact hH_lt_L

theorem twoAgentEF1Tree_correct (m : ℕ) {v : Valuation 2 m} (hv : Nonneg v) :
    EF1Chores v (CompTree.eval v (twoAgentEF1Tree m)) := by
  by_cases hm0 : m = 0
  · subst hm0
    intro i j hne
    obtain ⟨e, _⟩ := hne
    exact Fin.elim0 e
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hmain : ∀ d lo hi, 1 ≤ lo → lo ≤ hi → hi ≤ m → hi - lo < 2 ^ d →
        bundleSum (v 0) (suffixSet m hi) ≤ bundleSum (v 0) (prefixSet m hi) →
        (lo = 1 ∨ bundleSum (v 0) (prefixSet m (lo - 1)) < bundleSum (v 0) (suffixSet m (lo - 1))) →
        EF1Chores v (CompTree.eval v (bsCutTree m d lo hi)) := by
      intro d
      induction d with
      | zero =>
        intro lo hi hlo1 hle hhim hspan hhi hlo
        have heq : lo = hi := by simp at hspan; omega
        subst heq
        exact cutBaseTree_correct hm hlo1 hhim hv hhi hlo
      | succ d ih =>
        intro lo hi hlo1 hle hhim hspan hhi hlo
        unfold bsCutTree
        split_ifs with hdone
        · have heq : lo = hi := by omega
          subst heq
          exact cutBaseTree_correct hm hlo1 hhim hv hhi hlo
        · have hlt : lo < hi := lt_of_not_ge hdone
          let mid := (lo + hi) / 2
          have hlo_mid : lo ≤ mid := by omega
          have hmid1 : 1 ≤ mid := by omega
          have hmidm : mid ≤ m := by omega
          have hspan1 : mid - lo < 2 ^ d := by rw [Nat.pow_succ'] at hspan; omega
          have hspan2 : hi - (mid + 1) < 2 ^ d := by rw [Nat.pow_succ'] at hspan; omega
          dsimp only [CompTree.eval]
          split_ifs with hq
          · exact ih lo mid hlo1 hlo_mid hmidm hspan1 hq hlo
          · have hlt_mid : bundleSum (v 0) (prefixSet m mid) < bundleSum (v 0) (suffixSet m mid) :=
              lt_of_not_ge hq
            have hmid_succ1 : 1 ≤ mid + 1 := by omega
            have hmid_succ_le : mid + 1 ≤ hi := by omega
            refine ih (mid + 1) hi hmid_succ1 hmid_succ_le hhim hspan2 hhi ?_
            right; simpa [Nat.add_sub_cancel] using hlt_mid
    unfold twoAgentEF1Tree
    simp only [hm0, ↓reduceDIte]
    have hpow : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by omega) m
    have hsuff_m : suffixSet m m = ∅ := by
      ext e; simp only [suffixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; exact e.isLt
    have hm_pass : bundleSum (v 0) (suffixSet m m) ≤ bundleSum (v 0) (prefixSet m m) := by
      rw [hsuff_m]
      unfold bundleSum
      rw [Finset.sum_empty]
      exact bundleSum_nonneg (hv 0) _
    exact hmain (Nat.clog 2 m) 1 m le_rfl hm le_rfl (by omega) hm_pass (Or.inl rfl)

/-! ### Two-Agent EF1 and PROP1 Adversary Lower Bounds -/

def unitChoresVal {n m : ℕ} (H : Finset (Fin m)) : Valuation n m :=
  fun _ e => if e ∈ H then 1 else 0

theorem unitChoresVal_nonneg {n m : ℕ} (H : Finset (Fin m)) :
    Nonneg (unitChoresVal H : Valuation n m) := by
  intro _ _; unfold unitChoresVal; split_ifs <;> norm_num

private theorem bundleSum_unitChoresVal {n m : ℕ} (H S : Finset (Fin m)) (i : Fin n) :
    bundleSum (unitChoresVal H i : Fin m → ℝ) S = ((S ∩ H).card : ℝ) := by
  unfold bundleSum unitChoresVal
  rw [← Finset.sum_filter]
  have hfilt : S.filter (fun e => e ∈ H) = S ∩ H := by ext e; simp [Finset.mem_inter]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem adversary_two_agent_card_le {m : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (T : CompTree 2 m) (G : Finset (Fin m))
    (hfail : ∀ H ⊆ G, H.card = k →
      ∀ i : Fin 2, (bundle (T.eval (unitChoresVal H)) i ∩ H).card ≤ k - 1) :
    G.card ≤ 2 ^ T.depth * (2 * (k - 1)) := by
  induction T generalizing G with
  | leaf A =>
    simp only [CompTree.depth, Nat.pow_zero, one_mul]
    by_contra! hgt
    have hsum : (bundle A 0 ∩ G).card + (bundle A 1 ∩ G).card = G.card := by
      have hdisj : Disjoint (bundle A 0 ∩ G) (bundle A 1 ∩ G) := by
        rw [Finset.disjoint_left]
        intro e h0 h1
        simp only [Finset.mem_inter, bundle, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
        have h01 := h0.1.symm.trans h1.1
        simp at h01
      have hunion : (bundle A 0 ∩ G) ∪ (bundle A 1 ∩ G) = G := by
        ext e
        simp only [Finset.mem_union, Finset.mem_inter, bundle, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases fin2_cases (A e) with h | h <;> simp [h]
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hbig : k ≤ (bundle A 0 ∩ G).card ∨ k ≤ (bundle A 1 ∩ G).card := by omega
    rcases hbig with h0 | h1
    · obtain ⟨H, hH_sub, hH_card⟩ := Finset.exists_subset_card_eq h0
      have hH_G : H ⊆ G := hH_sub.trans Finset.inter_subset_right
      have hH_A : H ⊆ bundle A 0 := hH_sub.trans Finset.inter_subset_left
      have hbound := hfail H hH_G hH_card 0
      have hinter : bundle A 0 ∩ H = H := Finset.inter_eq_right.mpr hH_A
      dsimp only [CompTree.eval] at hbound
      rw [hinter, hH_card] at hbound
      omega
    · obtain ⟨H, hH_sub, hH_card⟩ := Finset.exists_subset_card_eq h1
      have hH_G : H ⊆ G := hH_sub.trans Finset.inter_subset_right
      have hH_A : H ⊆ bundle A 1 := hH_sub.trans Finset.inter_subset_left
      have hbound := hfail H hH_G hH_card 1
      have hinter : bundle A 1 ∩ H = H := Finset.inter_eq_right.mpr hH_A
      dsimp only [CompTree.eval] at hbound
      rw [hinter, hH_card] at hbound
      omega
  | query i X Y l r ihl ihr =>
    let G1 := G ∩ (X \ Y)
    let G2 := G \ G1
    have hG1_sub : G1 ⊆ G := Finset.inter_subset_left
    have hG2_sub : G2 ⊆ G := Finset.sdiff_subset
    have hG1_eval : ∀ H ⊆ G1, H.card = k →
        CompTree.eval (unitChoresVal H) (.query i X Y l r) = CompTree.eval (unitChoresVal H) r := by
      intro H hH hcard
      dsimp only [CompTree.eval]
      rw [bundleSum_unitChoresVal, bundleSum_unitChoresVal]
      have hXH : X ∩ H = H := Finset.inter_eq_right.mpr fun e he =>
        ((Finset.mem_sdiff.mp (Finset.mem_inter.mp (hH he)).2).1)
      have hYH : Y ∩ H = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hH (Finset.mem_inter.mp he).2)).2).2
          (Finset.mem_inter.mp he).1
      rw [hXH, hYH, hcard, Finset.card_empty, Nat.cast_zero]
      have hnot : ¬ ((k : ℝ) ≤ 0) := by
        have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      simp only [hnot, ↓reduceIte]
    have hG2_eval : ∀ H ⊆ G2, H.card = k →
        CompTree.eval (unitChoresVal H) (.query i X Y l r) = CompTree.eval (unitChoresVal H) l := by
      intro H hH _
      dsimp only [CompTree.eval]
      rw [bundleSum_unitChoresVal, bundleSum_unitChoresVal]
      have hsub : X ∩ H ⊆ Y ∩ H := by
        intro e he
        obtain ⟨heX, heH⟩ := Finset.mem_inter.mp he
        have heG2 := Finset.mem_sdiff.mp (hH heH)
        have heG : e ∈ G := heG2.1
        have henotG1 : e ∉ G1 := heG2.2
        have heY : e ∈ Y := by
          by_contra hnotY
          exact henotG1 (Finset.mem_inter.mpr ⟨heG, Finset.mem_sdiff.mpr ⟨heX, hnotY⟩⟩)
        exact Finset.mem_inter.mpr ⟨heY, heH⟩
      have hle : (X ∩ H).card ≤ (Y ∩ H).card := Finset.card_le_card hsub
      have hle_r : ((X ∩ H).card : ℝ) ≤ ((Y ∩ H).card : ℝ) := by exact_mod_cast hle
      simp only [hle_r, ↓reduceIte]
    have h1 := ihr G1 fun H hH hc j => by
      have := hfail H (hH.trans hG1_sub) hc j
      rwa [hG1_eval H hH hc] at this
    have h2 := ihl G2 fun H hH hc j => by
      have := hfail H (hH.trans hG2_sub) hc j
      rwa [hG2_eval H hH hc] at this
    have hsumG : G1.card + G2.card = G.card := by
      have hsd := Finset.card_sdiff_add_card_inter G G1
      rw [Finset.inter_eq_right.mpr hG1_sub] at hsd
      dsimp only [G2]
      omega
    simp only [CompTree.depth]
    have hp1 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hp2 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    rw [add_comm 1 _, Nat.pow_succ']
    nlinarith

theorem two_agent_ef1_depth_lb {m : ℕ} (T : CompTree 2 m)
    (hcorr : ∀ v : Valuation 2 m, Nonneg v → EF1Chores v (T.eval v)) :
    m ≤ 2 ^ T.depth * 2 := by
  have hle := adversary_two_agent_card_le 2 (by omega) T Finset.univ fun H _ hcard i => by
    by_contra! hge
    simp only [Nat.reduceSub] at hge
    have hA := hcorr (unitChoresVal H) (unitChoresVal_nonneg H)
    let A := T.eval (unitChoresVal H)
    change EF1Chores (unitChoresVal H) A at hA
    have hcard_inter : 2 ≤ (bundle A i ∩ H).card := hge
    have hne : (bundle A i).Nonempty := by
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (bundle A i ∩ H).card)
      exact ⟨e, (Finset.mem_inter.mp he).1⟩
    let j : Fin 2 := if i = 0 then 1 else 0
    have hij : i ≠ j := by fin_cases i <;> simp [j]
    obtain ⟨e0, _, he0_le⟩ := hA i j hne
    rw [bundleSum_unitChoresVal, bundleSum_unitChoresVal] at he0_le
    have hsub_disj : Disjoint (bundle A i ∩ H) (bundle A j ∩ H) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have ha1 : A e = i := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
      have ha2 : A e = j := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
      exact hij (ha1.symm.trans ha2)
    have hsum_le : (bundle A i ∩ H).card + (bundle A j ∩ H).card ≤ H.card := by
      rw [← Finset.card_union_of_disjoint hsub_disj]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hj_zero : (bundle A j ∩ H).card = 0 := by omega
    have h_erase : (bundle A i ∩ H).card - 1 ≤ ((bundle A i).erase e0 ∩ H).card := by
      have heq : (bundle A i ∩ H).erase e0 = (bundle A i).erase e0 ∩ H := by
        ext e
        simp only [Finset.mem_erase, Finset.mem_inter]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
      rw [← heq]
      have := Finset.pred_card_le_card_erase (a := e0) (s := bundle A i ∩ H)
      omega
    have h1 : (1 : ℝ) ≤ (((bundle A i).erase e0 ∩ H).card : ℝ) := by
      have : 1 ≤ ((bundle A i).erase e0 ∩ H).card := by omega
      exact_mod_cast this
    rw [hj_zero, Nat.cast_zero] at he0_le
    linarith
  simpa using hle

theorem two_agent_prop1_depth_lb {m : ℕ} (T : CompTree 2 m)
    (hcorr : ∀ v : Valuation 2 m, Nonneg v → PROP1Chores v (T.eval v)) :
    m ≤ 2 ^ T.depth * 4 := by
  have hle := adversary_two_agent_card_le 3 (by omega) T Finset.univ fun H _ hcard i => by
    by_contra! hge
    simp only [Nat.reduceSub] at hge
    have hA := hcorr (unitChoresVal H) (unitChoresVal_nonneg H)
    let A := T.eval (unitChoresVal H)
    change PROP1Chores (unitChoresVal H) A at hA
    have hcard_inter : 3 ≤ (bundle A i ∩ H).card := hge
    have hne : (bundle A i).Nonempty := by
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (bundle A i ∩ H).card)
      exact ⟨e, (Finset.mem_inter.mp he).1⟩
    obtain ⟨e0, _, he0_le⟩ := hA i hne
    rw [bundleSum_unitChoresVal] at he0_le
    have htot : ∑ e' : Fin m, unitChoresVal H i e' = (H.card : ℝ) := by
      have := bundleSum_unitChoresVal H Finset.univ i
      simpa [bundleSum] using this
    rw [htot, hcard] at he0_le
    have heq : (bundle A i ∩ H).erase e0 = (bundle A i).erase e0 ∩ H := by
      ext e
      simp only [Finset.mem_erase, Finset.mem_inter]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    have h_erase : (bundle A i ∩ H).card - 1 ≤ ((bundle A i).erase e0 ∩ H).card := by
      rw [← heq]
      have := Finset.pred_card_le_card_erase (a := e0) (s := bundle A i ∩ H)
      omega
    have h2 : (2 : ℝ) ≤ (((bundle A i ∩ H).erase e0).card : ℝ) := by
      rw [heq]
      have : 2 ≤ ((bundle A i).erase e0 ∩ H).card := by omega
      exact_mod_cast this
    norm_num at he0_le
    linarith
  simpa using hle

/-! ### Variable-`n` Chore PROP1 & EF1 Query Lower Bound (`Ω(n log(m/n))`) -/

theorem central_binom_lower (k : ℕ) (hk : 1 ≤ k) :
    (16 : ℝ) ^ k ≤ 4 * (k : ℝ) * (Nat.centralBinom k : ℝ) ^ 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k'
    · norm_num [Nat.centralBinom]
    · have ih' := ih (Nat.succ_pos k')
      have hrec : ((k' + 1 : ℝ) + 1) * (Nat.centralBinom (k' + 2) : ℝ) =
          2 * (2 * (k' + 1 : ℝ) + 1) * (Nat.centralBinom (k' + 1) : ℝ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ (k' + 1)
      have hsq : ((k' + 1 : ℝ) + 1) ^ 2 * (Nat.centralBinom (k' + 2) : ℝ) ^ 2 =
          (2 * (2 * (k' + 1 : ℝ) + 1)) ^ 2 * (Nat.centralBinom (k' + 1) : ℝ) ^ 2 := by
        calc ((k' + 1 : ℝ) + 1) ^ 2 * (Nat.centralBinom (k' + 2) : ℝ) ^ 2
            = (((k' + 1 : ℝ) + 1) * (Nat.centralBinom (k' + 2) : ℝ)) ^ 2 := by ring
          _ = (2 * (2 * (k' + 1 : ℝ) + 1) * (Nat.centralBinom (k' + 1) : ℝ)) ^ 2 := by rw [hrec]
          _ = (2 * (2 * (k' + 1 : ℝ) + 1)) ^ 2 * (Nat.centralBinom (k' + 1) : ℝ) ^ 2 := by ring
      have h16 : (16 : ℝ) ^ (k' + 2) * ((k' + 1 : ℝ) + 1) ≤
          4 * ((k' + 1 : ℝ) + 1) ^ 2 * (Nat.centralBinom (k' + 2) : ℝ) ^ 2 := by
        have hpoly : 4 * (k' + 1 : ℝ) * ((k' + 1 : ℝ) + 1) ≤ (2 * (k' + 1 : ℝ) + 1) ^ 2 := by nlinarith
        have ih_cast : (16 : ℝ) ^ (k' + 1) ≤
            4 * (k' + 1 : ℝ) * (Nat.centralBinom (k' + 1) : ℝ) ^ 2 := by
          push_cast at ih'
          exact ih'
        calc (16 : ℝ) ^ (k' + 2) * ((k' + 1 : ℝ) + 1)
            = 16 * (16 : ℝ) ^ (k' + 1) * ((k' + 1 : ℝ) + 1) := by ring
          _ ≤ 16 * (4 * (k' + 1 : ℝ) * (Nat.centralBinom (k' + 1) : ℝ) ^ 2) * ((k' + 1 : ℝ) + 1) := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih_cast (by positivity)) (by positivity)
          _ = 16 * (4 * (k' + 1 : ℝ) * ((k' + 1 : ℝ) + 1)) * (Nat.centralBinom (k' + 1) : ℝ) ^ 2 := by ring
          _ ≤ 16 * (2 * (k' + 1 : ℝ) + 1) ^ 2 * (Nat.centralBinom (k' + 1) : ℝ) ^ 2 := by
              nlinarith [hpoly, show (0 : ℝ) ≤ (Nat.centralBinom (k' + 1) : ℝ) ^ 2 by positivity]
          _ = 4 * ((2 * (2 * (k' + 1 : ℝ) + 1)) ^ 2 * (Nat.centralBinom (k' + 1) : ℝ) ^ 2) := by ring
          _ = 4 * ((k' + 1 : ℝ) + 1) ^ 2 * (Nat.centralBinom (k' + 2) : ℝ) ^ 2 := by rw [← hsq]; ring
      have hk_pos : (0 : ℝ) < (k' + 1 : ℝ) + 1 := by positivity
      have hcast : (16 : ℝ) ^ (k' + 2) * ((k' + 1 : ℝ) + 1) ≤
          (4 * ((k' + 1 : ℝ) + 1) * (Nat.centralBinom (k' + 2) : ℝ) ^ 2) * ((k' + 1 : ℝ) + 1) := by
        linarith
      have hfin := le_of_mul_le_mul_right hcast hk_pos
      push_cast at hfin ⊢
      exact hfin

theorem central_binom_even_upper (k : ℕ) :
    (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) ^ 2 ≤ (4 : ℝ) ^ (2 * k) := by
  induction k with
  | zero => norm_num [Nat.centralBinom]
  | succ k ih =>
    have hrec : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcalc : (2 * ((k : ℝ) + 1) + 1) * (Nat.centralBinom (k + 1) : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 =
        4 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) ^ 2 := by
      calc (2 * ((k : ℝ) + 1) + 1) * (Nat.centralBinom (k + 1) : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2
          = (2 * (k : ℝ) + 3) * (((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ)) ^ 2 := by ring
        _ = (2 * (k : ℝ) + 3) * (2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ)) ^ 2 := by rw [hrec]
        _ = 4 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) ^ 2 := by ring
    have hcmp : (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) ≤ 4 * ((k : ℝ) + 1) ^ 2 := by nlinarith
    have hmul : (2 * ((k : ℝ) + 1) + 1) * (Nat.centralBinom (k + 1) : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 ≤
        16 * ((k : ℝ) + 1) ^ 2 * (4 : ℝ) ^ (2 * k) := by
      rw [hcalc]
      calc 4 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) ^ 2
          = 4 * ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3)) * ((2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) ^ 2) := by ring
        _ ≤ 4 * (4 * ((k : ℝ) + 1) ^ 2) * (4 : ℝ) ^ (2 * k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcmp (by positivity)) ih (by positivity) (by positivity)
        _ = 16 * ((k : ℝ) + 1) ^ 2 * (4 : ℝ) ^ (2 * k) := by ring
    have hp : 0 < ((k : ℝ) + 1) ^ 2 := sq_pos_of_pos hk1_pos
    have hmul2 : (2 * ((k : ℝ) + 1) + 1) * (Nat.centralBinom (k + 1) : ℝ) ^ 2 ≤
        16 * (4 : ℝ) ^ (2 * k) :=
      le_of_mul_le_mul_right (by linarith) hp
    push_cast
    calc (2 * ((k : ℝ) + 1) + 1) * (Nat.centralBinom (k + 1) : ℝ) ^ 2
        ≤ 16 * (4 : ℝ) ^ (2 * k) := hmul2
      _ = (4 : ℝ) ^ (2 * (k + 1)) := by rw [Nat.mul_add, pow_add]; norm_num; ring

theorem choose_upper_sq (s j : ℕ) :
    ((s : ℝ) + 1) * (Nat.choose s j : ℝ) ^ 2 ≤ (4 : ℝ) ^ s := by
  have hmid : (Nat.choose s j : ℝ) ≤ (Nat.choose s (s / 2) : ℝ) := by
    exact_mod_cast Nat.choose_le_middle j s
  have hsq : (Nat.choose s j : ℝ) ^ 2 ≤ (Nat.choose s (s / 2) : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [show (0 : ℝ) ≤ Nat.choose s j by positivity]) hmid
  refine le_trans (mul_le_mul_of_nonneg_left hsq (by positivity)) ?_
  rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : (k + k) / 2 = k := by omega
    rw [h2k, ← two_mul]
    simpa [Nat.centralBinom] using central_binom_even_upper k
  · have hodd : (2 * k + 1) / 2 = k := by omega
    rw [hodd]
    have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
      have h := Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1)
      rw [show 2 * k + 1 - (k + 1) = k by omega] at h
      exact h.symm
    have hcb : Nat.centralBinom (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
      rw [Nat.centralBinom, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        Nat.choose_succ_succ, hsym]
      omega
    have heven := central_binom_even_upper (k + 1)
    push_cast at heven
    have hcb_r : (Nat.centralBinom (k + 1) : ℝ) = 2 * (Nat.choose (2 * k + 1) k : ℝ) := by
      exact_mod_cast hcb
    rw [hcb_r] at heven
    have h1 : (2 * (k : ℝ) + 2) * (Nat.choose (2 * k + 1) k : ℝ) ^ 2 * 4 ≤
        (2 * ((k : ℝ) + 1) + 1) * (2 * (Nat.choose (2 * k + 1) k : ℝ)) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ (Nat.choose (2 * k + 1) k : ℝ) ^ 2 by positivity]
    have h2 : (2 * (k : ℝ) + 2) * (Nat.choose (2 * k + 1) k : ℝ) ^ 2 * 4 ≤ (4 : ℝ) ^ (2 * (k + 1)) :=
      h1.trans heven
    have hpow : (4 : ℝ) ^ (2 * (k + 1)) = (4 : ℝ) ^ (2 * k + 1) * 4 := by
      rw [Nat.mul_add, pow_add, pow_add]; norm_num; ring
    rw [hpow] at h2
    push_cast
    linarith

private theorem prod_powersetCard_bound {n m h t : ℕ} (S : Fin n → Finset (Fin m))
    (hsum : ∑ i : Fin n, (S i).card = 2 * h) (tgt : Fin n → ℕ)
    (ht_pos : 1 ≤ t) (htgt : ∀ i, t ≤ (S i).card + 1) (htgt_le : ∀ i, tgt i ≤ (S i).card) :
    ((Fintype.piFinset fun i : Fin n => (S i).powersetCard (tgt i)).card : ℝ) *
        (t : ℝ) ^ ((n : ℝ) / 2) ≤ (4 : ℝ) ^ h := by
  have _ := htgt_le
  let ProdSet := Fintype.piFinset fun i : Fin n => (S i).powersetCard (tgt i)
  have hprod_card : (ProdSet.card : ℝ) = ∏ i : Fin n, (Nat.choose (S i).card (tgt i) : ℝ) := by
    have : ProdSet.card = ∏ i : Fin n, ((S i).powersetCard (tgt i)).card := Fintype.card_piFinset _
    rw [this, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.card_powersetCard]
  have hfactor : ∀ i : Fin n,
      (Nat.choose (S i).card (tgt i) : ℝ) * Real.sqrt t ≤ (2 : ℝ) ^ (S i).card := by
    intro i
    have hup := choose_upper_sq (S i).card (tgt i)
    have h4 : (4 : ℝ) ^ (S i).card = ((2 : ℝ) ^ (S i).card) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    rw [h4] at hup
    have ht_le_si : (t : ℝ) ≤ (S i).card + 1 := by exact_mod_cast htgt i
    have hsq : ((Nat.choose (S i).card (tgt i) : ℝ) * Real.sqrt t) ^ 2 ≤
        ((2 : ℝ) ^ (S i).card) ^ 2 := by
      calc ((Nat.choose (S i).card (tgt i) : ℝ) * Real.sqrt t) ^ 2
          = (t : ℝ) * (Nat.choose (S i).card (tgt i) : ℝ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
        _ ≤ ((S i).card + 1 : ℝ) * (Nat.choose (S i).card (tgt i) : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right ht_le_si (by positivity)
        _ ≤ ((2 : ℝ) ^ (S i).card) ^ 2 := hup
    exact le_of_sq_le_sq hsq (by positivity)
  have hprod_le : (ProdSet.card : ℝ) * (Real.sqrt t) ^ n ≤ (4 : ℝ) ^ h := by
    rw [hprod_card, show (Real.sqrt t) ^ n = ∏ _i : Fin n, Real.sqrt t by simp]
    rw [← Finset.prod_mul_distrib]
    calc ∏ i : Fin n, ((Nat.choose (S i).card (tgt i) : ℝ) * Real.sqrt t)
        ≤ ∏ i : Fin n, (2 : ℝ) ^ (S i).card :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hfactor i)
      _ = (2 : ℝ) ^ (∑ i : Fin n, (S i).card) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = (2 : ℝ) ^ (2 * h) := by rw [hsum]
      _ = (4 : ℝ) ^ h := by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  have hrpow_eq : (t : ℝ) ^ ((n : ℝ) / 2) = (Real.sqrt t) ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    ring_nf
  rw [hrpow_eq]
  exact hprod_le

private theorem prod_powersetCard_t1_bound {n m h : ℕ} (S : Fin n → Finset (Fin m))
    (hsum : ∑ i : Fin n, (S i).card = 2 * h) (i0 : Fin n)
    (htgt_le : ∀ i, (if i = i0 then 0 else 1) ≤ (S i).card) :
    ((Fintype.piFinset fun i : Fin n => (S i).powersetCard (if i = i0 then 0 else 1)).card : ℝ) *
        (2 : ℝ) ^ (n - 1) ≤ (4 : ℝ) ^ h := by
  let tgt (i : Fin n) : ℕ := if i = i0 then 0 else 1
  let ProdSet := Fintype.piFinset fun i : Fin n => (S i).powersetCard (tgt i)
  have hprod_card : (ProdSet.card : ℝ) = ∏ i : Fin n, (Nat.choose (S i).card (tgt i) : ℝ) := by
    have : ProdSet.card = ∏ i : Fin n, ((S i).powersetCard (tgt i)).card := Fintype.card_piFinset _
    rw [this, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.card_powersetCard]
  have hnat_le : ∀ s : ℕ, 1 ≤ s → s ≤ 2 ^ (s - 1) := by
    intro s hs
    induction s with
    | zero => omega
    | succ s ih =>
      rcases s with _ | s'
      · norm_num
      · have ih' : s' + 1 ≤ 2 ^ s' := by simpa using ih (Nat.succ_pos s')
        rw [Nat.add_sub_cancel, Nat.pow_succ']
        omega
  have hfactor : ∀ i : Fin n,
      (Nat.choose (S i).card (tgt i) : ℝ) * (if i = i0 then 1 else 2) ≤ (2 : ℝ) ^ (S i).card := by
    intro i
    dsimp only [tgt]
    split_ifs with hi
    · simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
      exact_mod_cast Nat.one_le_pow (S i).card 2 (by omega)
    · rw [Nat.choose_one_right]
      have h1 : 1 ≤ (S i).card := by
        have h_le := htgt_le i
        simp only [hi, ↓reduceIte] at h_le
        exact h_le
      have hle := hnat_le (S i).card h1
      have hle_r : ((S i).card : ℝ) ≤ (2 : ℝ) ^ ((S i).card - 1) := by exact_mod_cast hle
      have hpow : (2 : ℝ) ^ (S i).card = (2 : ℝ) ^ ((S i).card - 1) * 2 := by
        rw [← pow_succ, show (S i).card - 1 + 1 = (S i).card by omega]
      rw [hpow]
      exact mul_le_mul_of_nonneg_right hle_r (by norm_num)
  have hprod_2 : (∏ i : Fin n, (if i = i0 then (1 : ℝ) else 2)) = (2 : ℝ) ^ (n - 1) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i0)]
    simp only [↓reduceIte, mul_one]
    have hrest : ∏ i ∈ Finset.univ.erase i0, (if i = i0 then (1 : ℝ) else 2) =
        ∏ _i ∈ Finset.univ.erase i0, (2 : ℝ) :=
      Finset.prod_congr rfl fun i hi => by
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        simp [hne]
    rw [hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
      Finset.card_univ, Fintype.card_fin]
  rw [hprod_card, ← hprod_2, ← Finset.prod_mul_distrib]
  calc ∏ i : Fin n, ((Nat.choose (S i).card (tgt i) : ℝ) * (if i = i0 then 1 else 2))
      ≤ ∏ i : Fin n, (2 : ℝ) ^ (S i).card :=
        Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hfactor i)
    _ = (2 : ℝ) ^ (∑ i : Fin n, (S i).card) := by rw [Finset.prod_pow_eq_pow_sum]
    _ = (2 : ℝ) ^ (2 * h) := by rw [hsum]
    _ = (4 : ℝ) ^ h := by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]

private theorem okSets_prop1_spec {n m h t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (hh : h = n * t - 1) (act : Finset (Fin m)) (A : Allocation n m)
    (H : Finset (Fin m)) (hH_sub : H ⊆ act) (hH_card : H.card = h)
    (hH_prop : PROP1Chores (unitChoresVal H) A) :
    let S : Fin n → Finset (Fin m) := fun i => bundle A i ∩ act
    ∃ i0 : Fin n, (H ∩ S i0).card = t - 1 ∧ ∀ i ≠ i0, (H ∩ S i).card = t := by
  classical
  intro S
  have hS_disj : ∀ i j, i ≠ j → Disjoint (S i) (S j) := fun i j hij => by
    rw [Finset.disjoint_left]
    intro e hi hj
    have h1 : A e = i := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
    have h2 : A e = j := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
    exact hij (h1.symm.trans h2)
  have hS_union : (Finset.univ : Finset (Fin n)).biUnion S = act := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_inter, bundle,
      Finset.mem_filter]
    exact ⟨fun ⟨_, _, he⟩ => he, fun he => ⟨A e, ⟨rfl, he⟩⟩⟩
  have hH_parts : ∑ i : Fin n, (H ∩ S i).card = h := by
    have hdisj : ∀ i j, i ≠ j → Disjoint (H ∩ S i) (H ∩ S j) := fun i j hij =>
      (hS_disj i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
    have hunion : (Finset.univ : Finset (Fin n)).biUnion (fun i => H ∩ S i) = H := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · rintro ⟨_, heH, _⟩; exact heH
      · intro heH
        have he_act := hH_sub heH
        rw [← hS_union] at he_act
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he_act
        exact ⟨i, heH, hi⟩
    rw [← Finset.card_biUnion (fun i _ j _ hij => hdisj i j hij), hunion, hH_card]
  have hnt : h + 1 = n * t := by
    have : 2 ≤ n * t := (by omega : 2 ≤ n).trans (Nat.le_mul_of_pos_right n ht)
    omega
  have hle_t : ∀ i : Fin n, (H ∩ S i).card ≤ t := by
    intro i
    by_contra! hgt
    have hne : (bundle A i).Nonempty := by
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (H ∩ S i).card)
      exact ⟨e, (Finset.mem_inter.mp (Finset.mem_inter.mp he).2).1⟩
    obtain ⟨e0, _, he0_le⟩ := hH_prop i hne
    rw [bundleSum_unitChoresVal] at he0_le
    have htot : ∑ e' : Fin m, unitChoresVal H i e' = (h : ℝ) := by
      have := bundleSum_unitChoresVal H Finset.univ i
      simp only [bundleSum, Finset.univ_inter] at this
      rw [this, hH_card]
    rw [htot] at he0_le
    have hsub_inter : H ∩ S i ⊆ bundle A i ∩ H := fun e he => by
      obtain ⟨heH, heSi⟩ := Finset.mem_inter.mp he
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp heSi).1, heH⟩
    have hcard_AiH : t + 1 ≤ (bundle A i ∩ H).card := (by omega : t + 1 ≤ (H ∩ S i).card).trans
      (Finset.card_le_card hsub_inter)
    have h_erase : t ≤ ((bundle A i).erase e0 ∩ H).card := by
      have heq : (bundle A i ∩ H).erase e0 = (bundle A i).erase e0 ∩ H := by
        ext e
        simp only [Finset.mem_erase, Finset.mem_inter]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
      rw [← heq]
      have := Finset.pred_card_le_card_erase (a := e0) (s := bundle A i ∩ H)
      omega
    have ht_r : (n : ℝ) * (t : ℝ) ≤ (n : ℝ) * (((bundle A i).erase e0 ∩ H).card : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h_erase) (by positivity)
    have hnt_r : (h : ℝ) + 1 = (n : ℝ) * (t : ℝ) := by exact_mod_cast hnt
    linarith
  have hex_lt : ∃ i0 : Fin n, (H ∩ S i0).card < t := by
    by_contra! hge
    have hsum_ge : ∑ _i : Fin n, t ≤ ∑ i : Fin n, (H ∩ S i).card :=
      Finset.sum_le_sum fun i _ => hge i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_ge
    omega
  obtain ⟨i0, hi0⟩ := hex_lt
  have hall_rest : ∀ i ≠ i0, (H ∩ S i).card = t := by
    intro i hne
    by_contra! hne_t
    have hlt_i : (H ∩ S i).card ≤ t - 1 := by have := hle_t i; omega
    have hlt_i0 : (H ∩ S i0).card ≤ t - 1 := by omega
    have hsum_le : ∑ j : Fin n, (H ∩ S j).card ≤
        ∑ j : Fin n, if j = i0 ∨ j = i then t - 1 else t := by
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with hj
      · rcases hj with rfl | rfl <;> assumption
      · exact hle_t j
    have hsum_rhs : (∑ j : Fin n, if j = i0 ∨ j = i then t - 1 else t) + 2 = n * t := by
      have : ∑ j : Fin n, (if j = i0 ∨ j = i then t - 1 else t) +
          ∑ j : Fin n, (if j = i0 ∨ j = i then 1 else 0) = ∑ _j : Fin n, t := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> omega
      have h2 : ∑ j : Fin n, (if j = i0 ∨ j = i then 1 else 0) = 2 := by
        rw [← Finset.card_filter]
        have hfilt : (Finset.univ : Finset (Fin n)).filter (fun j => j = i0 ∨ j = i) = {i0, i} := by
          ext j; simp
        rw [hfilt, Finset.card_pair hne.symm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
      omega
    omega
  refine ⟨i0, ?_, hall_rest⟩
  have hsum_split : (H ∩ S i0).card + ∑ i ∈ Finset.univ.erase i0, (H ∩ S i).card = h := by
    rw [← hH_parts, add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i0)]
  have hrest : ∑ i ∈ Finset.univ.erase i0, (H ∩ S i).card = (n - 1) * t := by
    have : ∑ i ∈ Finset.univ.erase i0, (H ∩ S i).card = ∑ _i ∈ Finset.univ.erase i0, t :=
      Finset.sum_congr rfl fun i hi => hall_rest i (Finset.mem_erase.mp hi).1
    rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have : (H ∩ S i0).card + (n - 1) * t = n * t - 1 := by rw [← hrest, hsum_split]; omega
  have hnt_sub : n * t = (n - 1) * t + t := by
    calc n * t = ((n - 1) + 1) * t := by congr 1; omega
      _ = (n - 1) * t + t := by ring
  omega

theorem var_n_prop1_depth_lb {n m t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (hm : 2 * (n * t - 1) ≤ m) (T : CompTree n m)
    (hcorr : ∀ v : Valuation n m, Nonneg v → PROP1Chores v (T.eval v)) :
    (t : ℝ) ^ ((n : ℝ) / 2) ≤ (2 ^ T.depth : ℝ) * (2 * (n : ℝ) * Real.sqrt (n * t - 1)) := by
  classical
  let h := n * t - 1
  have hh_pos : 1 ≤ h := by
    have : 2 ≤ n * t := (by omega : 2 ≤ n).trans (Nat.le_mul_of_pos_right n ht)
    omega
  let act : Finset (Fin m) := Finset.univ.filter fun e => e.val < 2 * h
  have hact_card : act.card = 2 * h := by
    have hbij : act = (Finset.range (2 * h)).attach.image
        (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hm⟩) := by
      ext e
      simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro he; exact ⟨e.val, he, Fin.ext rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (Fin.mk.inj h)),
      Finset.card_attach, Finset.card_range]
  let powH : Finset (Finset (Fin m)) := act.powersetCard h
  have hpowH_card : powH.card = Nat.centralBinom h := by
    rw [Finset.card_powersetCard, hact_card]; rfl
  let okSets (A : Allocation n m) : Finset (Finset (Fin m)) :=
    powH.filter fun H => PROP1Chores (unitChoresVal H) A
  have hok_cover : powH ⊆ T.leaves.toFinset.biUnion okSets := fun H hH =>
    Finset.mem_biUnion.mpr ⟨T.eval (unitChoresVal H),
      List.mem_toFinset.mpr (T.eval_mem_leaves _),
      Finset.mem_filter.mpr ⟨hH, hcorr (unitChoresVal H) (unitChoresVal_nonneg H)⟩⟩
  have hok_bound : ∀ A : Allocation n m,
      ((okSets A).card : ℝ) * (t : ℝ) ^ ((n : ℝ) / 2) ≤ (n : ℝ) * (4 : ℝ) ^ h := by
    intro A
    let S : Fin n → Finset (Fin m) := fun i => bundle A i ∩ act
    have hS_disj : ∀ i j, i ≠ j → Disjoint (S i) (S j) := fun i j hij => by
      rw [Finset.disjoint_left]
      intro e hi hj
      have h1 : A e = i := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
      have h2 : A e = j := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
      exact hij (h1.symm.trans h2)
    have hS_union : (Finset.univ : Finset (Fin n)).biUnion S = act := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_inter, bundle,
        Finset.mem_filter]
      exact ⟨fun ⟨_, _, he⟩ => he, fun he => ⟨A e, ⟨rfl, he⟩⟩⟩
    have hS_sum : ∑ i : Fin n, (S i).card = 2 * h := by
      rw [← hact_card, ← hS_union, Finset.card_biUnion]
      intro i _ j _ hij; exact hS_disj i j hij
    let bucket (i0 : Fin n) : Finset (Finset (Fin m)) :=
      okSets A |>.filter fun H => (H ∩ S i0).card = t - 1 ∧ ∀ i ≠ i0, (H ∩ S i).card = t
    have hcov_buckets : okSets A ⊆ Finset.univ.biUnion bucket := fun H hH => by
      obtain ⟨hH_pow, hH_prop⟩ := Finset.mem_filter.mp hH
      obtain ⟨hH_sub, hH_card⟩ := Finset.mem_powersetCard.mp hH_pow
      obtain ⟨i0, h1, h2⟩ := okSets_prop1_spec hn ht rfl act A H hH_sub hH_card hH_prop
      exact Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ i0, Finset.mem_filter.mpr ⟨hH, h1, h2⟩⟩
    have hbucket_le : ∀ i0 : Fin n,
        ((bucket i0).card : ℝ) * (t : ℝ) ^ ((n : ℝ) / 2) ≤ (4 : ℝ) ^ h := by
      intro i0
      let tgt (i : Fin n) : ℕ := if i = i0 then t - 1 else t
      let ProdSet := Fintype.piFinset fun i : Fin n => (S i).powersetCard (tgt i)
      let f : Finset (Fin m) → (i : Fin n) → Finset (Fin m) := fun H i => H ∩ S i
      have hmap : ∀ H ∈ bucket i0, f H ∈ ProdSet := fun H hH => by
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hH
        rw [Fintype.mem_piFinset]
        intro i
        refine Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, ?_⟩
        dsimp only [f, tgt]; split_ifs with hi
        · subst hi; exact h1
        · exact h2 i hi
      have hinj : ∀ H1 ∈ bucket i0, ∀ H2 ∈ bucket i0, f H1 = f H2 → H1 = H2 := by
        intro H1 h1 H2 h2 heq
        have hsub_act : ∀ H ∈ bucket i0, H ⊆ act := fun H hH =>
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).1).1
        have hunion_H : ∀ H ∈ bucket i0, (Finset.univ : Finset (Fin n)).biUnion (f H) = H := by
          intro H hH
          ext e
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, f, Finset.mem_inter]
          constructor
          · rintro ⟨_, heH, _⟩; exact heH
          · intro heH
            have he_act := hsub_act H hH heH
            rw [← hS_union] at he_act
            obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he_act
            exact ⟨i, heH, hi⟩
        rw [← hunion_H H1 h1, ← hunion_H H2 h2, heq]
      have hcard_le : (bucket i0).card ≤ ProdSet.card :=
        Finset.card_le_card_of_injOn f hmap hinj
      by_cases hvalid : ∀ i, tgt i ≤ (S i).card
      · have hgt : ∀ i, t ≤ (S i).card + 1 := fun i => by
          have := hvalid i; dsimp only [tgt] at this; split_ifs at this <;> omega
        have hprod := prod_powersetCard_bound S hS_sum tgt ht hgt hvalid
        have hcard_r : ((bucket i0).card : ℝ) ≤ (ProdSet.card : ℝ) := by exact_mod_cast hcard_le
        exact (mul_le_mul_of_nonneg_right hcard_r (by positivity)).trans hprod
      · push Not at hvalid
        obtain ⟨ibad, hbad⟩ := hvalid
        have hzero : Nat.choose (S ibad).card (tgt ibad) = 0 := Nat.choose_eq_zero_of_lt hbad
        have hprod_card : ProdSet.card = ∏ i : Fin n, ((S i).powersetCard (tgt i)).card :=
          Fintype.card_piFinset _
        have hprod_zero : ProdSet.card = 0 := by
          rw [hprod_card]
          exact Finset.prod_eq_zero (Finset.mem_univ ibad) (by rw [Finset.card_powersetCard, hzero])
        have hcard0 : (bucket i0).card = 0 := by omega
        rw [hcard0, Nat.cast_zero, zero_mul]
        positivity
    have hsum_buckets : ((okSets A).card : ℝ) ≤ ∑ i0 : Fin n, ((bucket i0).card : ℝ) := by
      have : (okSets A).card ≤ ∑ i0 : Fin n, (bucket i0).card :=
        (Finset.card_le_card hcov_buckets).trans Finset.card_biUnion_le
      exact_mod_cast this
    calc ((okSets A).card : ℝ) * (t : ℝ) ^ ((n : ℝ) / 2)
        ≤ (∑ i0 : Fin n, ((bucket i0).card : ℝ)) * (t : ℝ) ^ ((n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hsum_buckets (by positivity)
      _ = ∑ i0 : Fin n, ((bucket i0).card : ℝ) * (t : ℝ) ^ ((n : ℝ) / 2) := Finset.sum_mul _ _ _
      _ ≤ ∑ _i0 : Fin n, (4 : ℝ) ^ h := Finset.sum_le_sum fun i0 _ => hbucket_le i0
      _ = (n : ℝ) * (4 : ℝ) ^ h := by simp [Finset.sum_const, nsmul_eq_mul]
  have hunion_le : (powH.card : ℝ) ≤ ∑ A ∈ T.leaves.toFinset, ((okSets A).card : ℝ) := by
    have : powH.card ≤ ∑ A ∈ T.leaves.toFinset, (okSets A).card :=
      (Finset.card_le_card hok_cover).trans Finset.card_biUnion_le
    exact_mod_cast this
  have hleaves_le : (T.leaves.toFinset.card : ℝ) ≤ (2 ^ T.depth : ℝ) := by
    have : T.leaves.toFinset.card ≤ 2 ^ T.depth :=
      (List.toFinset_card_le T.leaves).trans T.leaves_length_le
    exact_mod_cast this
  have hmain_r : (powH.card : ℝ) * (t : ℝ) ^ ((n : ℝ) / 2) ≤
      (2 ^ T.depth : ℝ) * (n : ℝ) * (4 : ℝ) ^ h := by
    calc (powH.card : ℝ) * (t : ℝ) ^ ((n : ℝ) / 2)
        ≤ (∑ A ∈ T.leaves.toFinset, ((okSets A).card : ℝ)) * (t : ℝ) ^ ((n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hunion_le (by positivity)
      _ = ∑ A ∈ T.leaves.toFinset, ((okSets A).card : ℝ) * (t : ℝ) ^ ((n : ℝ) / 2) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _A ∈ T.leaves.toFinset, (n : ℝ) * (4 : ℝ) ^ h :=
          Finset.sum_le_sum fun A _ => hok_bound A
      _ = (T.leaves.toFinset.card : ℝ) * ((n : ℝ) * (4 : ℝ) ^ h) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ T.depth : ℝ) * ((n : ℝ) * (4 : ℝ) ^ h) :=
          mul_le_mul_of_nonneg_right hleaves_le (by positivity)
      _ = (2 ^ T.depth : ℝ) * (n : ℝ) * (4 : ℝ) ^ h := by ring
  have hcb_r : (4 : ℝ) ^ h ≤ (Nat.centralBinom h : ℝ) * (2 * Real.sqrt h) := by
    have hlow := central_binom_lower h hh_pos
    have hsq : ((4 : ℝ) ^ h) ^ 2 ≤ ((Nat.centralBinom h : ℝ) * (2 * Real.sqrt h)) ^ 2 := by
      calc ((4 : ℝ) ^ h) ^ 2 = (16 : ℝ) ^ h := by
            rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
        _ ≤ 4 * (h : ℝ) * (Nat.centralBinom h : ℝ) ^ 2 := hlow
        _ = ((Nat.centralBinom h : ℝ) * (2 * Real.sqrt h)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    exact le_of_sq_le_sq hsq (by positivity)
  rw [hpowH_card] at hmain_r
  have h4h_pos : (0 : ℝ) < (4 : ℝ) ^ h := by positivity
  have hcomb : (4 : ℝ) ^ h * (t : ℝ) ^ ((n : ℝ) / 2) ≤
      (4 : ℝ) ^ h * ((2 ^ T.depth : ℝ) * (2 * (n : ℝ) * Real.sqrt h)) := by
    calc (4 : ℝ) ^ h * (t : ℝ) ^ ((n : ℝ) / 2)
        ≤ ((Nat.centralBinom h : ℝ) * (2 * Real.sqrt h)) * (t : ℝ) ^ ((n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hcb_r (by positivity)
      _ = ((Nat.centralBinom h : ℝ) * (t : ℝ) ^ ((n : ℝ) / 2)) * (2 * Real.sqrt h) := by ring
      _ ≤ ((2 ^ T.depth : ℝ) * (n : ℝ) * (4 : ℝ) ^ h) * (2 * Real.sqrt h) :=
          mul_le_mul_of_nonneg_right hmain_r (by positivity)
      _ = (4 : ℝ) ^ h * ((2 ^ T.depth : ℝ) * (2 * (n : ℝ) * Real.sqrt h)) := by ring
  have hres := (mul_le_mul_iff_right₀ h4h_pos).mp hcomb
  have hsub : ((n * t - 1 : ℕ) : ℝ) = (n : ℝ) * t - 1 := by
    have h1 : 1 ≤ n * t := (by omega : 2 ≤ n).trans (Nat.le_mul_of_pos_right n ht) |>.trans' (by omega)
    rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_one]
  dsimp only [h] at hres
  rwa [hsub] at hres

theorem var_n_prop1_depth_lb_t1 {n m : ℕ} (hn : 2 ≤ n) (hm : 2 * (n - 1) ≤ m)
    (T : CompTree n m)
    (hcorr : ∀ v : Valuation n m, Nonneg v → PROP1Chores v (T.eval v)) :
    (2 : ℝ) ^ (n - 1) ≤ (2 ^ T.depth : ℝ) * (2 * (n : ℝ) * Real.sqrt (n - 1)) := by
  classical
  let h := n - 1
  have hh_pos : 1 ≤ h := by omega
  let act : Finset (Fin m) := Finset.univ.filter fun e => e.val < 2 * h
  have hact_card : act.card = 2 * h := by
    have hbij : act = (Finset.range (2 * h)).attach.image
        (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hm⟩) := by
      ext e
      simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro he; exact ⟨e.val, he, Fin.ext rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (Fin.mk.inj h)),
      Finset.card_attach, Finset.card_range]
  let powH : Finset (Finset (Fin m)) := act.powersetCard h
  have hpowH_card : powH.card = Nat.centralBinom h := by
    rw [Finset.card_powersetCard, hact_card]; rfl
  let okSets (A : Allocation n m) : Finset (Finset (Fin m)) :=
    powH.filter fun H => PROP1Chores (unitChoresVal H) A
  have hok_cover : powH ⊆ T.leaves.toFinset.biUnion okSets := fun H hH =>
    Finset.mem_biUnion.mpr ⟨T.eval (unitChoresVal H),
      List.mem_toFinset.mpr (T.eval_mem_leaves _),
      Finset.mem_filter.mpr ⟨hH, hcorr (unitChoresVal H) (unitChoresVal_nonneg H)⟩⟩
  have hok_bound : ∀ A : Allocation n m,
      ((okSets A).card : ℝ) * (2 : ℝ) ^ (n - 1) ≤ (n : ℝ) * (4 : ℝ) ^ h := by
    intro A
    let S : Fin n → Finset (Fin m) := fun i => bundle A i ∩ act
    have hS_disj : ∀ i j, i ≠ j → Disjoint (S i) (S j) := fun i j hij => by
      rw [Finset.disjoint_left]
      intro e hi hj
      have h1 : A e = i := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
      have h2 : A e = j := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
      exact hij (h1.symm.trans h2)
    have hS_union : (Finset.univ : Finset (Fin n)).biUnion S = act := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_inter, bundle,
        Finset.mem_filter]
      exact ⟨fun ⟨_, _, he⟩ => he, fun he => ⟨A e, ⟨rfl, he⟩⟩⟩
    have hS_sum : ∑ i : Fin n, (S i).card = 2 * h := by
      rw [← hact_card, ← hS_union, Finset.card_biUnion]
      intro i _ j _ hij; exact hS_disj i j hij
    let bucket (i0 : Fin n) : Finset (Finset (Fin m)) :=
      okSets A |>.filter fun H => (H ∩ S i0).card = 0 ∧ ∀ i ≠ i0, (H ∩ S i).card = 1
    have hcov_buckets : okSets A ⊆ Finset.univ.biUnion bucket := fun H hH => by
      obtain ⟨hH_pow, hH_prop⟩ := Finset.mem_filter.mp hH
      obtain ⟨hH_sub, hH_card⟩ := Finset.mem_powersetCard.mp hH_pow
      obtain ⟨i0, h1, h2⟩ := okSets_prop1_spec hn le_rfl (by omega) act A H hH_sub hH_card hH_prop
      exact Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ i0, Finset.mem_filter.mpr ⟨hH, h1, h2⟩⟩
    have hbucket_le : ∀ i0 : Fin n,
        ((bucket i0).card : ℝ) * (2 : ℝ) ^ (n - 1) ≤ (4 : ℝ) ^ h := by
      intro i0
      let tgt (i : Fin n) : ℕ := if i = i0 then 0 else 1
      let ProdSet := Fintype.piFinset fun i : Fin n => (S i).powersetCard (tgt i)
      let f : Finset (Fin m) → (i : Fin n) → Finset (Fin m) := fun H i => H ∩ S i
      have hmap : ∀ H ∈ bucket i0, f H ∈ ProdSet := fun H hH => by
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hH
        rw [Fintype.mem_piFinset]
        intro i
        refine Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, ?_⟩
        dsimp only [f, tgt]; split_ifs with hi
        · subst hi; exact h1
        · exact h2 i hi
      have hinj : ∀ H1 ∈ bucket i0, ∀ H2 ∈ bucket i0, f H1 = f H2 → H1 = H2 := by
        intro H1 h1 H2 h2 heq
        have hsub_act : ∀ H ∈ bucket i0, H ⊆ act := fun H hH =>
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).1).1
        have hunion_H : ∀ H ∈ bucket i0, (Finset.univ : Finset (Fin n)).biUnion (f H) = H := by
          intro H hH
          ext e
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, f, Finset.mem_inter]
          constructor
          · rintro ⟨_, heH, _⟩; exact heH
          · intro heH
            have he_act := hsub_act H hH heH
            rw [← hS_union] at he_act
            obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he_act
            exact ⟨i, heH, hi⟩
        rw [← hunion_H H1 h1, ← hunion_H H2 h2, heq]
      have hcard_le : (bucket i0).card ≤ ProdSet.card :=
        Finset.card_le_card_of_injOn f hmap hinj
      by_cases hvalid : ∀ i, tgt i ≤ (S i).card
      · have hprod := prod_powersetCard_t1_bound S hS_sum i0 hvalid
        have hcard_r : ((bucket i0).card : ℝ) ≤ (ProdSet.card : ℝ) := by exact_mod_cast hcard_le
        exact (mul_le_mul_of_nonneg_right hcard_r (by positivity)).trans hprod
      · push Not at hvalid
        obtain ⟨ibad, hbad⟩ := hvalid
        have hzero : Nat.choose (S ibad).card (tgt ibad) = 0 := Nat.choose_eq_zero_of_lt hbad
        have hprod_card : ProdSet.card = ∏ i : Fin n, ((S i).powersetCard (tgt i)).card :=
          Fintype.card_piFinset _
        have hprod_zero : ProdSet.card = 0 := by
          rw [hprod_card]
          exact Finset.prod_eq_zero (Finset.mem_univ ibad) (by rw [Finset.card_powersetCard, hzero])
        have hcard0 : (bucket i0).card = 0 := by omega
        rw [hcard0, Nat.cast_zero, zero_mul]
        positivity
    have hsum_buckets : ((okSets A).card : ℝ) ≤ ∑ i0 : Fin n, ((bucket i0).card : ℝ) := by
      have : (okSets A).card ≤ ∑ i0 : Fin n, (bucket i0).card :=
        (Finset.card_le_card hcov_buckets).trans Finset.card_biUnion_le
      exact_mod_cast this
    calc ((okSets A).card : ℝ) * (2 : ℝ) ^ (n - 1)
        ≤ (∑ i0 : Fin n, ((bucket i0).card : ℝ)) * (2 : ℝ) ^ (n - 1) :=
          mul_le_mul_of_nonneg_right hsum_buckets (by positivity)
      _ = ∑ i0 : Fin n, ((bucket i0).card : ℝ) * (2 : ℝ) ^ (n - 1) := Finset.sum_mul _ _ _
      _ ≤ ∑ _i0 : Fin n, (4 : ℝ) ^ h := Finset.sum_le_sum fun i0 _ => hbucket_le i0
      _ = (n : ℝ) * (4 : ℝ) ^ h := by simp [Finset.sum_const, nsmul_eq_mul]
  have hunion_le : (powH.card : ℝ) ≤ ∑ A ∈ T.leaves.toFinset, ((okSets A).card : ℝ) := by
    have : powH.card ≤ ∑ A ∈ T.leaves.toFinset, (okSets A).card :=
      (Finset.card_le_card hok_cover).trans Finset.card_biUnion_le
    exact_mod_cast this
  have hleaves_le : (T.leaves.toFinset.card : ℝ) ≤ (2 ^ T.depth : ℝ) := by
    have : T.leaves.toFinset.card ≤ 2 ^ T.depth :=
      (List.toFinset_card_le T.leaves).trans T.leaves_length_le
    exact_mod_cast this
  have hmain_r : (powH.card : ℝ) * (2 : ℝ) ^ (n - 1) ≤
      (2 ^ T.depth : ℝ) * (n : ℝ) * (4 : ℝ) ^ h := by
    calc (powH.card : ℝ) * (2 : ℝ) ^ (n - 1)
        ≤ (∑ A ∈ T.leaves.toFinset, ((okSets A).card : ℝ)) * (2 : ℝ) ^ (n - 1) :=
          mul_le_mul_of_nonneg_right hunion_le (by positivity)
      _ = ∑ A ∈ T.leaves.toFinset, ((okSets A).card : ℝ) * (2 : ℝ) ^ (n - 1) := Finset.sum_mul _ _ _
      _ ≤ ∑ _A ∈ T.leaves.toFinset, (n : ℝ) * (4 : ℝ) ^ h := Finset.sum_le_sum fun A _ => hok_bound A
      _ = (T.leaves.toFinset.card : ℝ) * ((n : ℝ) * (4 : ℝ) ^ h) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ T.depth : ℝ) * ((n : ℝ) * (4 : ℝ) ^ h) := mul_le_mul_of_nonneg_right hleaves_le (by positivity)
      _ = (2 ^ T.depth : ℝ) * (n : ℝ) * (4 : ℝ) ^ h := by ring
  have hcb_r : (4 : ℝ) ^ h ≤ (Nat.centralBinom h : ℝ) * (2 * Real.sqrt h) := by
    have hlow := central_binom_lower h hh_pos
    have hsq : ((4 : ℝ) ^ h) ^ 2 ≤ ((Nat.centralBinom h : ℝ) * (2 * Real.sqrt h)) ^ 2 := by
      calc ((4 : ℝ) ^ h) ^ 2 = (16 : ℝ) ^ h := by
            rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
        _ ≤ 4 * (h : ℝ) * (Nat.centralBinom h : ℝ) ^ 2 := hlow
        _ = ((Nat.centralBinom h : ℝ) * (2 * Real.sqrt h)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    exact le_of_sq_le_sq hsq (by positivity)
  rw [hpowH_card] at hmain_r
  have h4h_pos : (0 : ℝ) < (4 : ℝ) ^ h := by positivity
  have hcomb : (4 : ℝ) ^ h * (2 : ℝ) ^ (n - 1) ≤
      (4 : ℝ) ^ h * ((2 ^ T.depth : ℝ) * (2 * (n : ℝ) * Real.sqrt h)) := by
    calc (4 : ℝ) ^ h * (2 : ℝ) ^ (n - 1)
        ≤ ((Nat.centralBinom h : ℝ) * (2 * Real.sqrt h)) * (2 : ℝ) ^ (n - 1) :=
          mul_le_mul_of_nonneg_right hcb_r (by positivity)
      _ = ((Nat.centralBinom h : ℝ) * (2 : ℝ) ^ (n - 1)) * (2 * Real.sqrt h) := by ring
      _ ≤ ((2 ^ T.depth : ℝ) * (n : ℝ) * (4 : ℝ) ^ h) * (2 * Real.sqrt h) :=
          mul_le_mul_of_nonneg_right hmain_r (by positivity)
      _ = (4 : ℝ) ^ h * ((2 ^ T.depth : ℝ) * (2 * (n : ℝ) * Real.sqrt h)) := by ring
  have hres := (mul_le_mul_iff_right₀ h4h_pos).mp hcomb
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  dsimp only [h] at hres
  rwa [hsub] at hres

theorem var_n_prop1_depth_log_lb {n m t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (hm : 2 * (n * t - 1) ≤ m) (T : CompTree n m)
    (hcorr : ∀ v : Valuation n m, Nonneg v → PROP1Chores v (T.eval v)) :
    (n : ℝ) / 2 * Real.logb 2 t - Real.logb 2 (2 * (n : ℝ) * Real.sqrt (n * t - 1)) ≤
      (T.depth : ℝ) := by
  have hmul := var_n_prop1_depth_lb hn ht hm T hcorr
  have h_pos_t : (0 : ℝ) < t := by exact_mod_cast ht
  have h_pos_n : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hh_pos : (0 : ℝ) < (n : ℝ) * t - 1 := by
    have h1 : 2 ≤ n * t := (by omega : 2 ≤ n).trans (Nat.le_mul_of_pos_right n ht)
    have h1r : (2 : ℝ) ≤ (n : ℝ) * t := by exact_mod_cast h1
    linarith
  have hcoef_pos : (0 : ℝ) < 2 * (n : ℝ) * Real.sqrt ((n : ℝ) * t - 1) := by positivity
  have h2d_pos : (0 : ℝ) < (2 ^ T.depth : ℝ) := by positivity
  have hlog : Real.logb 2 ((t : ℝ) ^ ((n : ℝ) / 2)) ≤
      Real.logb 2 ((2 ^ T.depth : ℝ) * (2 * (n : ℝ) * Real.sqrt ((n : ℝ) * t - 1))) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hmul
  rw [Real.logb_rpow_eq_mul_logb_of_pos h_pos_t,
    Real.logb_mul h2d_pos.ne' hcoef_pos.ne',
    show (2 ^ T.depth : ℝ) = (2 : ℝ) ^ (T.depth : ℕ) by norm_cast,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  linarith

theorem var_n_ef1_depth_log_lb {n m t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (hm : 2 * (n * t - 1) ≤ m) (T : CompTree n m)
    (hcorr : ∀ v : Valuation n m, Nonneg v → EF1Chores v (T.eval v)) :
    (n : ℝ) / 2 * Real.logb 2 t - Real.logb 2 (2 * (n : ℝ) * Real.sqrt (n * t - 1)) ≤
      (T.depth : ℝ) :=
  var_n_prop1_depth_log_lb hn ht hm T fun v hv => ef1_implies_prop1 v _ (hcorr v hv)

end CompMMS.QueryComplexity
