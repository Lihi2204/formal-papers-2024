module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Maike Buchin, Joachim
   Gudmundsson, Aleksandr Popov, Sampson Wong, "Map-Matching Queries under Fréchet Distance on
   Low-Density Spanners", arXiv:2407.19304, https://arxiv.org/abs/2407.19304. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compressed Dyadic Quadtrees/Octrees and Centroid Point Location

This module implements `d`-dimensional half-open dyadic boxes, canonical dyadic covers (`≤ 2^d`
boxes), compressed dyadic trees (`≤ 2 |F| + 1` nodes, out-degree `≤ 2^d`), and centroid-based
hierarchical point location (`≤ (2^d + 1) (log₂ N + 1)` box-containment steps), supporting both
the 2D compressed quadtree in Section 4.2 (`lem:cluster_ds`) and the 3D compressed octree for
low-density trough point location in Section 5 (`lem:ld_ds`).
-/

public section

namespace Papers.arxiv_2407_19304

/-! ### `d`-dimensional half-open dyadic boxes -/

/-- A `d`-dimensional half-open dyadic box `∏ᵢ [coordᵢ · 2^scale, (coordᵢ + 1) · 2^scale)`. -/
@[ext]
structure DyadicBox (d : ℕ) where
  /-- Integer dyadic scale `k` (side length `2^k`). -/
  scale : ℤ
  /-- Integer grid coordinates at scale `k`. -/
  coord : Fin d → ℤ
  deriving DecidableEq

namespace DyadicBox

variable {d : ℕ}

/-- Side length `2^scale` of a dyadic box. -/
noncomputable def side (B : DyadicBox d) : ℝ := (2 : ℝ) ^ B.scale

theorem side_pos (B : DyadicBox d) : 0 < B.side := by
  unfold side; positivity

theorem side_eq (B : DyadicBox d) : B.side = (2 : ℝ) ^ B.scale := by rfl

/-- Membership of a Euclidean point `x ∈ ℝ^d` in the half-open dyadic box `B`. -/
def mem (B : DyadicBox d) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin d,
    (B.coord i : ℝ) * B.side ≤ x i ∧ x i < ((B.coord i + 1 : ℤ) : ℝ) * B.side

theorem mem_iff {B : DyadicBox d} {x : EuclideanSpace ℝ (Fin d)} :
    B.mem x ↔ ∀ i : Fin d,
      (B.coord i : ℝ) * B.side ≤ x i ∧ x i < ((B.coord i + 1 : ℤ) : ℝ) * B.side := by rfl

/-- Center of a dyadic box `B`. -/
noncomputable def center (B : DyadicBox d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ((B.coord i : ℝ) + 1 / 2) * B.side

theorem center_mem (B : DyadicBox d) : B.mem B.center := by
  intro i
  have hs := B.side_pos
  change (B.coord i : ℝ) * B.side ≤ ((B.coord i : ℝ) + 1 / 2) * B.side ∧
    ((B.coord i : ℝ) + 1 / 2) * B.side < ((B.coord i + 1 : ℤ) : ℝ) * B.side
  simp only [Int.cast_add, Int.cast_one]
  constructor <;> nlinarith

/-- Unique dyadic box at scale `k` containing `x`. -/
noncomputable def cellAt (k : ℤ) (x : EuclideanSpace ℝ (Fin d)) : DyadicBox d where
  scale := k
  coord := fun i ↦ Int.floor (x i / (2 : ℝ) ^ k)

theorem cellAt_scale (k : ℤ) (x : EuclideanSpace ℝ (Fin d)) : (cellAt k x).scale = k := by rfl

theorem mem_cellAt (k : ℤ) (x : EuclideanSpace ℝ (Fin d)) : (cellAt k x).mem x := by
  intro i
  have hs : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  simp only [cellAt, side, Int.cast_add, Int.cast_one]
  constructor
  · exact (le_div_iff₀ hs).mp (Int.floor_le (x i / (2 : ℝ) ^ k))
  · exact (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (x i / (2 : ℝ) ^ k))

theorem eq_cellAt_of_mem {B : DyadicBox d} {x : EuclideanSpace ℝ (Fin d)} (hx : B.mem x) :
    B = cellAt B.scale x := by
  ext i
  · rfl
  · simp only [cellAt]
    have hs := B.side_pos
    rcases hx i with ⟨hlo, hhi⟩
    symm
    rw [Int.floor_eq_iff]
    refine ⟨(le_div_iff₀ hs).mpr hlo, (div_lt_iff₀ hs).mpr ?_⟩
    simpa [Int.cast_add, Int.cast_one] using hhi

/-- Ancestor dyadic box of `B` at scale `k` (valid whenever `B.scale ≤ k`). -/
def parent (B : DyadicBox d) (k : ℤ) : DyadicBox d where
  scale := k
  coord := fun i ↦ B.coord i / ((2 ^ (k - B.scale).toNat : ℕ) : ℤ)

theorem parent_coord (B : DyadicBox d) (k : ℤ) (i : Fin d) :
    (B.parent k).coord i = B.coord i / ((2 ^ (k - B.scale).toNat : ℕ) : ℤ) := by rfl

theorem parent_self (B : DyadicBox d) : B.parent B.scale = B := by
  ext i
  · rfl
  · simp [parent]

private theorem zpow_sub_mul_natPow (s k : ℤ) (h : s ≤ k) :
    (2 : ℝ) ^ k = ((2 ^ (k - s).toNat : ℕ) : ℝ) * (2 : ℝ) ^ s := by
  have hsub : (k - s : ℤ) = ((k - s).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have hk : k = ((k - s).toNat : ℤ) + s := by omega
  conv_lhs => rw [hk, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  norm_cast

theorem mem_parent_of_mem {B : DyadicBox d} {k : ℤ} (h : B.scale ≤ k)
    {x : EuclideanSpace ℝ (Fin d)} (hx : B.mem x) : (B.parent k).mem x := by
  intro i
  set m : ℕ := 2 ^ (k - B.scale).toNat
  have hm_pos : (0 : ℤ) < (m : ℤ) := by positivity
  have hdiv : (m : ℤ) * (B.coord i / (m : ℤ)) ≤ B.coord i := by
    have heq := Int.mul_ediv_add_emod (B.coord i) (m : ℤ)
    have hnn := Int.emod_nonneg (B.coord i) hm_pos.ne'
    linarith
  have hdiv_hi : B.coord i + 1 ≤ (m : ℤ) * (B.coord i / (m : ℤ) + 1) := by
    have heq := Int.mul_ediv_add_emod (B.coord i) (m : ℤ)
    have hlt := Int.emod_lt_of_pos (B.coord i) hm_pos
    linarith
  have hdivR : (m : ℝ) * ((B.coord i / (m : ℤ) : ℤ) : ℝ) ≤ (B.coord i : ℝ) := by
    exact_mod_cast hdiv
  have hdiv_hiR : ((B.coord i + 1 : ℤ) : ℝ) ≤
      (m : ℝ) * ((B.coord i / (m : ℤ) + 1 : ℤ) : ℝ) := by
    exact_mod_cast hdiv_hi
  have hside : (B.parent k).side = (m : ℝ) * B.side := by
    simp only [parent, side]
    exact zpow_sub_mul_natPow B.scale k h
  have hs := B.side_pos
  rcases hx i with ⟨hlo, hhi⟩
  simp only [parent]
  rw [show ((⟨k, fun j ↦ B.coord j / (m : ℤ)⟩ : DyadicBox d).side) = (m : ℝ) * B.side
    from hside]
  constructor
  · calc ((B.coord i / (m : ℤ) : ℤ) : ℝ) * ((m : ℝ) * B.side)
        = ((m : ℝ) * ((B.coord i / (m : ℤ) : ℤ) : ℝ)) * B.side := by ring
      _ ≤ (B.coord i : ℝ) * B.side := mul_le_mul_of_nonneg_right hdivR hs.le
      _ ≤ x i := hlo
  · calc x i < ((B.coord i + 1 : ℤ) : ℝ) * B.side := hhi
      _ ≤ ((m : ℝ) * ((B.coord i / (m : ℤ) + 1 : ℤ) : ℝ)) * B.side :=
          mul_le_mul_of_nonneg_right hdiv_hiR hs.le
      _ = ((B.coord i / (m : ℤ) + 1 : ℤ) : ℝ) * ((m : ℝ) * B.side) := by ring

theorem parent_eq_of_mem {A B : DyadicBox d} (h : A.scale ≤ B.scale)
    {x : EuclideanSpace ℝ (Fin d)} (hA : A.mem x) (hB : B.mem x) :
    A.parent B.scale = B := by
  have h1 := mem_parent_of_mem h hA
  have heq1 := eq_cellAt_of_mem h1
  have heq2 := eq_cellAt_of_mem hB
  simpa [parent] using heq1.trans heq2.symm

theorem parent_parent {B : DyadicBox d} {k₁ k₂ : ℤ} (h₁ : B.scale ≤ k₁) (h₂ : k₁ ≤ k₂) :
    (B.parent k₁).parent k₂ = B.parent k₂ := by
  have hx := mem_parent_of_mem h₁ B.center_mem
  have hx2 := mem_parent_of_mem (le_trans h₁ h₂) B.center_mem
  exact parent_eq_of_mem (show (B.parent k₁).scale ≤ (B.parent k₂).scale from h₂) hx hx2

/-- Decidable containment `A ⊆ B` of dyadic boxes. -/
def subbox (A B : DyadicBox d) : Prop :=
  A.scale ≤ B.scale ∧ A.parent B.scale = B

theorem subbox_iff {A B : DyadicBox d} :
    A.subbox B ↔ A.scale ≤ B.scale ∧ A.parent B.scale = B := by rfl

instance : DecidableRel (subbox (d := d)) := fun A B ↦
  inferInstanceAs (Decidable (A.scale ≤ B.scale ∧ A.parent B.scale = B))

/-- Strict containment `A ⊊ B` of dyadic boxes. -/
def strictSubbox (A B : DyadicBox d) : Prop :=
  A.scale < B.scale ∧ A.parent B.scale = B

instance : DecidableRel (strictSubbox (d := d)) := fun A B ↦
  inferInstanceAs (Decidable (A.scale < B.scale ∧ A.parent B.scale = B))

theorem subbox_refl (A : DyadicBox d) : A.subbox A :=
  ⟨le_rfl, A.parent_self⟩

theorem subbox_of_strictSubbox {A B : DyadicBox d} (h : A.strictSubbox B) : A.subbox B :=
  ⟨h.1.le, h.2⟩

theorem subbox_scale_le {A B : DyadicBox d} (h : A.subbox B) : A.scale ≤ B.scale :=
  h.1

theorem strictSubbox_scale_lt {A B : DyadicBox d} (h : A.strictSubbox B) : A.scale < B.scale :=
  h.1

theorem subbox_trans {A B C : DyadicBox d} (h1 : A.subbox B) (h2 : B.subbox C) : A.subbox C :=
  ⟨le_trans h1.1 h2.1, by
    have h := parent_parent (B := A) h1.1 h2.1
    rw [h1.2, h2.2] at h
    exact h.symm⟩

theorem strictSubbox_trans_subbox {A B C : DyadicBox d}
    (h1 : A.strictSubbox B) (h2 : B.subbox C) : A.strictSubbox C :=
  ⟨lt_of_lt_of_le h1.1 h2.1, (subbox_trans (subbox_of_strictSubbox h1) h2).2⟩

theorem strictSubbox_of_subbox_of_ne {A B : DyadicBox d} (h : A.subbox B) (hne : A ≠ B) :
    A.strictSubbox B := by
  refine ⟨lt_of_le_of_ne h.1 fun heq ↦ hne ?_, h.2⟩
  rw [← h.2, ← heq, A.parent_self]

theorem mem_of_subbox {A B : DyadicBox d} (h : A.subbox B) {x : EuclideanSpace ℝ (Fin d)}
    (hx : A.mem x) : B.mem x := by
  rw [← h.2]; exact mem_parent_of_mem h.1 hx

theorem subbox_iff_mem_subset {A B : DyadicBox d} :
    A.subbox B ↔ A.scale ≤ B.scale ∧ ∀ x, A.mem x → B.mem x := by
  constructor
  · exact fun h ↦ ⟨h.1, fun _ hx ↦ mem_of_subbox h hx⟩
  · rintro ⟨hle, hsub⟩
    exact ⟨hle, parent_eq_of_mem hle A.center_mem (hsub A.center A.center_mem)⟩

/-- **Laminarity of dyadic boxes**: any two dyadic boxes that share a point are nested. -/
theorem laminar {A B : DyadicBox d} {x : EuclideanSpace ℝ (Fin d)} (hA : A.mem x) (hB : B.mem x) :
    A.subbox B ∨ B.subbox A := by
  rcases le_total A.scale B.scale with h | h
  · exact Or.inl ⟨h, parent_eq_of_mem h hA hB⟩
  · exact Or.inr ⟨h, parent_eq_of_mem h hB hA⟩

/-- Sub-orthant `Fin d → Bool` of `R` containing `A` (valid whenever `A.strictSubbox R`). -/
def subOrthant (R A : DyadicBox d) : Fin d → Bool :=
  fun i ↦ ((A.parent (R.scale - 1)).coord i) % 2 == 1

theorem parent_pred_eq_iff_subOrthant {R A B : DyadicBox d}
    (hA : A.strictSubbox R) (hB : B.strictSubbox R) :
    A.parent (R.scale - 1) = B.parent (R.scale - 1) ↔ subOrthant R A = subOrthant R B := by
  have hA1 : A.scale < R.scale := hA.1
  have hB1 : B.scale < R.scale := hB.1
  have hAm : (A.parent (R.scale - 1)).parent R.scale = R := by
    rw [parent_parent (by omega) (by omega), hA.2]
  have hBm : (B.parent (R.scale - 1)).parent R.scale = R := by
    rw [parent_parent (by omega) (by omega), hB.2]
  constructor
  · intro heq; unfold subOrthant; rw [heq]
  · intro hso
    ext i
    · rfl
    · have hAdiv : ((A.parent (R.scale - 1)).coord i) / 2 = R.coord i := by
        have := congr_arg (fun C : DyadicBox d ↦ C.coord i) hAm
        simpa [parent, show (R.scale - (R.scale - 1)).toNat = 1 by omega] using this
      have hBdiv : ((B.parent (R.scale - 1)).coord i) / 2 = R.coord i := by
        have := congr_arg (fun C : DyadicBox d ↦ C.coord i) hBm
        simpa [parent, show (R.scale - (R.scale - 1)).toNat = 1 by omega] using this
      have hAmod_nn : 0 ≤ ((A.parent (R.scale - 1)).coord i) % 2 :=
        Int.emod_nonneg _ (by norm_num)
      have hAmod_lt : ((A.parent (R.scale - 1)).coord i) % 2 < 2 :=
        Int.emod_lt_of_pos _ (by norm_num)
      have hBmod_nn : 0 ≤ ((B.parent (R.scale - 1)).coord i) % 2 :=
        Int.emod_nonneg _ (by norm_num)
      have hBmod_lt : ((B.parent (R.scale - 1)).coord i) % 2 < 2 :=
        Int.emod_lt_of_pos _ (by norm_num)
      have hsoi : (((A.parent (R.scale - 1)).coord i) % 2 == 1) =
          (((B.parent (R.scale - 1)).coord i) % 2 == 1) := congr_fun hso i
      have hmod_eq : ((A.parent (R.scale - 1)).coord i) % 2 =
          ((B.parent (R.scale - 1)).coord i) % 2 := by
        have hA01 : ((A.parent (R.scale - 1)).coord i) % 2 = 0 ∨
            ((A.parent (R.scale - 1)).coord i) % 2 = 1 := by omega
        have hB01 : ((B.parent (R.scale - 1)).coord i) % 2 = 0 ∨
            ((B.parent (R.scale - 1)).coord i) % 2 = 1 := by omega
        rcases hA01 with h1 | h1 <;> rcases hB01 with h2 | h2 <;>
          rw [h1, h2] at hsoi ⊢ <;> simp at hsoi ⊢
      have hAe := Int.mul_ediv_add_emod ((A.parent (R.scale - 1)).coord i) 2
      have hBe := Int.mul_ediv_add_emod ((B.parent (R.scale - 1)).coord i) 2
      rw [hAdiv] at hAe; rw [hBdiv] at hBe
      linarith

theorem subOrthant_eq_of_subbox {R A B : DyadicBox d}
    (hAB : A.subbox B) (hBR : B.strictSubbox R) :
    subOrthant R A = subOrthant R B := by
  have hAR : A.strictSubbox R :=
    ⟨lt_of_le_of_lt hAB.1 hBR.1, (subbox_trans hAB ⟨hBR.1.le, hBR.2⟩).2⟩
  rw [← parent_pred_eq_iff_subOrthant hAR hBR]
  have h1 : A.scale ≤ B.scale := hAB.1
  have hB1 : B.scale < R.scale := hBR.1
  have h2 : B.scale ≤ R.scale - 1 := by omega
  rw [← parent_parent h1 h2, hAB.2]

theorem subOrthant_ne_disjoint {R A B : DyadicBox d}
    (hA : A.strictSubbox R) (hB : B.strictSubbox R)
    (hne : subOrthant R A ≠ subOrthant R B) (x : EuclideanSpace ℝ (Fin d)) :
    ¬ (A.mem x ∧ B.mem x) := by
  rintro ⟨hxA, hxB⟩
  have hA1 : A.scale < R.scale := hA.1
  have hB1 : B.scale < R.scale := hB.1
  have h1 := mem_parent_of_mem (show A.scale ≤ R.scale - 1 by omega) hxA
  have h2 := mem_parent_of_mem (show B.scale ≤ R.scale - 1 by omega) hxB
  have heq : A.parent (R.scale - 1) = B.parent (R.scale - 1) := by
    have e1 := eq_cellAt_of_mem h1
    have e2 := eq_cellAt_of_mem h2
    simpa [parent] using e1.trans e2.symm
  exact hne ((parent_pred_eq_iff_subOrthant hA hB).mp heq)

private def lcaGo (R A B : DyadicBox d) (t : ℕ) : ℤ :=
  let m : ℤ := max A.scale B.scale
  let span : ℕ := (R.scale - m).toNat
  if t ≥ span then R.scale
  else if A.parent (m + t) = B.parent (m + t) then m + t
  else lcaGo R A B (t + 1)
termination_by (R.scale - max A.scale B.scale).toNat - t

/-- Lowest common dyadic ancestor of two disjoint strict subboxes `A, B ⊊ R`. -/
def lca (R A B : DyadicBox d) : DyadicBox d :=
  A.parent (lcaGo R A B 0)

private theorem lcaGo_spec (R A B : DyadicBox d) (hA : A.strictSubbox R) (hB : B.strictSubbox R)
    (hdisj : ¬ A.subbox B ∧ ¬ B.subbox A) :
    let m : ℤ := max A.scale B.scale
    let span : ℕ := (R.scale - m).toNat
    ∀ t : ℕ, t ≤ span → (∀ j < t, A.parent (m + j) ≠ B.parent (m + j)) →
      let k := lcaGo R A B t
      m < k ∧ k ≤ R.scale ∧ A.parent k = B.parent k ∧ A.parent (k - 1) ≠ B.parent (k - 1) := by
  intro m span t
  have hm_lt : m < R.scale := max_lt hA.1 hB.1
  have hspan_eq : (span : ℤ) = R.scale - m := Int.toNat_of_nonneg (by omega)
  induction hrem : span - t generalizing t with
  | zero =>
    intro hle hprev
    have ht : t = span := by omega
    have hgo : lcaGo R A B t = R.scale := by
      conv_lhs => unfold lcaGo; dsimp only
      have hge : t ≥ (R.scale - max A.scale B.scale).toNat := by omega
      simp only [hge, ↓reduceIte]
    have hspan_pos : 0 < span := by omega
    have hprev1 : A.parent (R.scale - 1) ≠ B.parent (R.scale - 1) := by
      have h := hprev (span - 1) (by omega)
      have heq : m + ((span - 1 : ℕ) : ℤ) = R.scale - 1 := by omega
      rwa [heq] at h
    simpa only [hgo] using ⟨hm_lt, le_rfl, hA.2.trans hB.2.symm, hprev1⟩
  | succ rem ih =>
    intro hle hprev
    have ht_lt : t < span := by omega
    have hnotge : ¬ t ≥ (R.scale - max A.scale B.scale).toNat := by omega
    by_cases heq : A.parent (m + t) = B.parent (m + t)
    · have hgo : lcaGo R A B t = m + t := by
        conv_lhs => unfold lcaGo; dsimp only
        have heq' : A.parent (max A.scale B.scale + t) = B.parent (max A.scale B.scale + t) := heq
        simp only [hnotge, ↓reduceIte, heq']; rfl
      have ht_pos : 0 < t := by
        by_contra ht0
        have ht0' : t = 0 := by omega
        rw [ht0', Nat.cast_zero, add_zero] at heq
        rcases le_total A.scale B.scale with h | h
        · have hmB : m = B.scale := max_eq_right h
          rw [hmB, B.parent_self] at heq
          exact hdisj.1 ⟨h, heq⟩
        · have hmA : m = A.scale := max_eq_left h
          rw [hmA, A.parent_self] at heq
          exact hdisj.2 ⟨h, heq.symm⟩
      have hprev1 : A.parent (m + t - 1) ≠ B.parent (m + t - 1) := by
        have h := hprev (t - 1) (by omega)
        have heq' : m + ((t - 1 : ℕ) : ℤ) = m + (t : ℤ) - 1 := by omega
        rwa [heq'] at h
      refine ⟨by omega, by omega, ?_, ?_⟩
      · simpa only [hgo] using heq
      · simpa only [hgo] using hprev1
    · have hgo : lcaGo R A B t = lcaGo R A B (t + 1) := by
        conv_lhs => unfold lcaGo; dsimp only
        have hne' : A.parent (max A.scale B.scale + t) ≠ B.parent (max A.scale B.scale + t) := heq
        simp only [hnotge, ↓reduceIte, hne']
      rw [hgo]
      exact ih (t + 1) (by omega) (by omega) fun j hj ↦ by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact hprev j hlt
        · exact heq

theorem lca_spec {R A B : DyadicBox d} (hA : A.strictSubbox R) (hB : B.strictSubbox R)
    (hdisj : ¬ A.subbox B ∧ ¬ B.subbox A) :
    let L := lca R A B
    A.strictSubbox L ∧ B.strictSubbox L ∧ L.subbox R ∧ subOrthant L A ≠ subOrthant L B := by
  have hs := lcaGo_spec R A B hA hB hdisj 0 (Nat.zero_le _) (fun j hj ↦ by omega)
  dsimp only at hs
  rcases hs with ⟨hgt, hleR, hpar, hne_pred⟩
  have hAL : A.strictSubbox (lca R A B) := by
    refine ⟨lt_of_le_of_lt (le_max_left _ _) hgt, rfl⟩
  have hBL : B.strictSubbox (lca R A B) := by
    refine ⟨lt_of_le_of_lt (le_max_right _ _) hgt, hpar.symm⟩
  have hLR : (lca R A B).subbox R := by
    refine ⟨hleR, ?_⟩
    change (A.parent (lcaGo R A B 0)).parent R.scale = R
    rw [parent_parent (show A.scale ≤ lcaGo R A B 0 from (lt_of_le_of_lt (le_max_left _ _) hgt).le)
      hleR, hA.2]
  have hso : subOrthant (lca R A B) A ≠ subOrthant (lca R A B) B := by
    intro hso
    exact hne_pred ((parent_pred_eq_iff_subOrthant hAL hBL).mpr hso)
  exact ⟨hAL, hBL, hLR, hso⟩

/-! ### Canonical dyadic cover (`≤ 2^d` boxes) of any axis-aligned cube -/

/-- Canonical scale `k` for a cube of half-side `r > 0`: satisfies `2r < 2^k ≤ 4r`. -/
noncomputable def canonicalScale (r : ℝ) : ℤ :=
  Int.floor (Real.log (2 * r) / Real.log 2) + 1

theorem canonicalScale_bounds {r : ℝ} (hr : 0 < r) :
    2 * r < (2 : ℝ) ^ canonicalScale r ∧ (2 : ℝ) ^ canonicalScale r ≤ 4 * r := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2r : 0 < 2 * r := by positivity
  set k := canonicalScale r
  have hlo : Real.log (2 * r) / Real.log 2 < (k : ℝ) := by
    simp only [k, canonicalScale, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one _
  have hhi : (k : ℝ) - 1 ≤ Real.log (2 * r) / Real.log 2 := by
    simp only [k, canonicalScale, Int.cast_add, Int.cast_one, add_sub_cancel_right]
    exact Int.floor_le _
  have hpow_eq : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  constructor
  · have h1 : Real.log (2 * r) < (k : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp hlo
    rw [hpow_eq, ← Real.exp_log h2r]
    exact Real.exp_lt_exp.mpr h1
  · have h1 : ((k : ℝ) - 1) * Real.log 2 ≤ Real.log (2 * r) := (le_div_iff₀ hlog2).mp hhi
    have h2 : (k : ℝ) * Real.log 2 ≤ Real.log (4 * r) := by
      have : Real.log (4 * r) = Real.log 2 + Real.log (2 * r) := by
        rw [show 4 * r = 2 * (2 * r) by ring, Real.log_mul (by norm_num) h2r.ne']
      linarith
    rw [hpow_eq, ← Real.exp_log (show (0 : ℝ) < 4 * r by positivity)]
    exact Real.exp_le_exp.mpr h2

/-- Canonical cover of the `L_∞` ball `B_∞(c, r)` by at most `2^d` dyadic boxes of side
`∈ (2r, 4r]`. -/
noncomputable def canonicalCover (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Finset (DyadicBox d) :=
  let k := canonicalScale r
  let s := (2 : ℝ) ^ k
  (Finset.univ : Finset (Fin d → Bool)).image fun b ↦
    { scale := k
      coord := fun i ↦ Int.floor ((c i - r) / s) + if b i then 1 else 0 }

theorem card_canonicalCover_le (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (canonicalCover c r).card ≤ 2 ^ d := by
  calc (canonicalCover c r).card
      ≤ (Finset.univ : Finset (Fin d → Bool)).card := Finset.card_image_le
    _ = 2 ^ d := by simp [Fintype.card_pi]

theorem canonicalCover_side {c : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {B : DyadicBox d} (hB : B ∈ canonicalCover c r) :
    2 * r < B.side ∧ B.side ≤ 4 * r := by
  obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hB
  exact canonicalScale_bounds hr

theorem mem_canonicalCover_of_linf {c x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hx : ∀ i : Fin d, |x i - c i| ≤ r) :
    ∃ B ∈ canonicalCover c r, B.mem x := by
  set k := canonicalScale r
  set s := (2 : ℝ) ^ k
  have hs_pos : 0 < s := by positivity
  have ⟨hs_gt, _⟩ := canonicalScale_bounds hr
  let q : Fin d → ℤ := fun i ↦ Int.floor ((c i - r) / s)
  let b : Fin d → Bool := fun i ↦ decide (Int.floor (x i / s) ≠ q i)
  refine ⟨⟨k, fun i ↦ q i + if b i then 1 else 0⟩,
    Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩, ?_⟩
  have hcell : (cellAt k x).mem x := mem_cellAt k x
  have hcoord_eq : ∀ i : Fin d, q i + (if b i then 1 else 0) = Int.floor (x i / s) := by
    intro i
    have hxi := abs_le.mp (hx i)
    have hlo_div : (c i - r) / s ≤ x i / s :=
      div_le_div_of_nonneg_right (by linarith) hs_pos.le
    have hhi_div : x i / s < (c i - r) / s + 1 := by
      have : x i - (c i - r) ≤ 2 * r := by linarith
      have : (x i - (c i - r)) / s < 1 := (div_lt_one hs_pos).mpr (by linarith)
      rw [sub_div] at this; linarith
    have hq_le : q i ≤ Int.floor (x i / s) := Int.floor_mono hlo_div
    have hq_hi : Int.floor (x i / s) ≤ q i + 1 := by
      have h1 : x i / s < ((q i + 2 : ℤ) : ℝ) := by
        have hlt := Int.lt_floor_add_one ((c i - r) / s)
        push_cast; linarith
      have h2 : Int.floor (x i / s) < q i + 2 := (Int.floor_lt).mpr (by exact_mod_cast h1)
      omega
    by_cases hne : Int.floor (x i / s) ≠ q i
    · have hbi : b i = true := decide_eq_true hne
      rw [hbi]; simp only [↓reduceIte]; omega
    · push Not at hne
      have hbi : b i = false := decide_eq_false (not_not.mpr hne)
      rw [hbi]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact hne.symm
  intro i
  simpa [cellAt, side, hcoord_eq i] using hcell i

theorem linf_le_of_mem_canonicalCover {c x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {B : DyadicBox d} (hB : B ∈ canonicalCover c r) (hx : B.mem x) (i : Fin d) :
    |x i - c i| ≤ 7 * r := by
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hB
  set k := canonicalScale r
  set s := (2 : ℝ) ^ k
  have hs_pos : 0 < s := by positivity
  have ⟨hs_gt, hs_le⟩ := canonicalScale_bounds hr
  rcases hx i with ⟨hlo, hhi⟩
  have hfl_le : (Int.floor ((c i - r) / s) : ℝ) * s ≤ c i - r :=
    (le_div_iff₀ hs_pos).mp (Int.floor_le _)
  have hfl_gt : c i - r < ((Int.floor ((c i - r) / s) : ℝ) + 1) * s :=
    (div_lt_iff₀ hs_pos).mp (Int.lt_floor_add_one _)
  simp only [side] at hlo hhi
  rw [abs_le]
  cases hb : b i <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero, Int.cast_add,
    Int.cast_one] at hlo hhi <;> constructor <;> nlinarith

/-! ### Orthant root bounding boxes for arbitrary finite families -/

/-- Orthant sign vector of a point `x ∈ ℝ^d` (`true` for `x i ≥ 0`, `false` for `x i < 0`). -/
noncomputable def orthantOfPoint (x : EuclideanSpace ℝ (Fin d)) : Fin d → Bool :=
  fun i ↦ decide (0 ≤ x i)

/-- Orthant sign vector of a dyadic box `B` (`true` for `coord i ≥ 0`, `false` for `coord i < 0`).
-/
def orthantOfBox (B : DyadicBox d) : Fin d → Bool :=
  fun i ↦ decide (0 ≤ B.coord i)

theorem orthantOfBox_eq_of_mem {B : DyadicBox d} {x : EuclideanSpace ℝ (Fin d)} (hx : B.mem x) :
    orthantOfBox B = orthantOfPoint x := by
  funext i
  have hs := B.side_pos
  rcases hx i with ⟨hlo, hhi⟩
  simp only [orthantOfBox, orthantOfPoint]
  by_cases hc : 0 ≤ B.coord i
  · have hx0 : 0 ≤ x i := by
      have : (0 : ℝ) ≤ (B.coord i : ℝ) := by exact_mod_cast hc
      nlinarith
    simp [hc, hx0]
  · have hc1 : B.coord i + 1 ≤ 0 := by omega
    have hxneg : ¬ 0 ≤ x i := by
      have : ((B.coord i + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hc1
      nlinarith
    simp [hc, hxneg]

/-- Root dyadic box at scale `K` covering all boxes in orthant `o` up to scale `K`. -/
def orthantRoot (o : Fin d → Bool) (K : ℤ) : DyadicBox d where
  scale := K
  coord := fun i ↦ if o i then 0 else -1

theorem orthantRoot_scale (o : Fin d → Bool) (K : ℤ) : (orthantRoot o K).scale = K := by rfl

theorem orthantOfBox_orthantRoot (o : Fin d → Bool) (K : ℤ) :
    orthantOfBox (orthantRoot o K) = o := by
  funext i; simp only [orthantOfBox, orthantRoot]; by_cases h : o i <;> simp [h]

theorem orthantRoot_subbox_of_le (o : Fin d → Bool) {K₀ K : ℤ} (h : K₀ ≤ K) :
    (orthantRoot o K₀).subbox (orthantRoot o K) := by
  refine ⟨h, ?_⟩
  ext i
  · rfl
  · simp only [parent, orthantRoot]
    set m : ℕ := 2 ^ (K - K₀).toNat
    have hm : (0 : ℤ) < (m : ℤ) := by positivity
    cases o i <;> simp only [↓reduceIte, Bool.false_eq_true, Int.zero_ediv]
    have h1 : (-1 : ℤ) = (m : ℤ) * (-1) + ((m : ℤ) - 1) := by ring
    conv_lhs => rw [h1]
    rw [Int.mul_add_ediv_left _ _ hm.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]

theorem exists_orthantRoot_scale (F : Finset (DyadicBox d)) :
    ∃ K : ℤ, ∀ B ∈ F, B.subbox (orthantRoot (orthantOfBox B) K) := by
  classical
  by_cases hne : F.Nonempty
  · let maxS : ℤ := F.sup' hne (fun B ↦ B.scale)
    let maxC : ℕ := F.sup' hne (fun B ↦
      (Finset.univ : Finset (Fin d)).sup (fun i ↦ (B.coord i).natAbs))
    let K : ℤ := maxS + (maxC + 1 : ℕ)
    refine ⟨K, fun B hB ↦ ?_⟩
    have hSle : B.scale ≤ maxS := Finset.le_sup' (fun C : DyadicBox d ↦ C.scale) hB
    have hKle : B.scale ≤ K := by omega
    refine ⟨hKle, ?_⟩
    ext i
    · rfl
    · simp only [parent, orthantRoot, orthantOfBox]
      set m : ℕ := 2 ^ (K - B.scale).toNat
      have hexp : maxC + 1 ≤ (K - B.scale).toNat := by omega
      have hC_le : (B.coord i).natAbs ≤ maxC := by
        have h1 : (B.coord i).natAbs ≤
            (Finset.univ : Finset (Fin d)).sup (fun j ↦ (B.coord j).natAbs) :=
          Finset.le_sup (f := fun j ↦ (B.coord j).natAbs) (Finset.mem_univ i)
        exact le_trans h1 (Finset.le_sup' (fun C : DyadicBox d ↦
          (Finset.univ : Finset (Fin d)).sup (fun j ↦ (C.coord j).natAbs)) hB)
      have hm_gt : (B.coord i).natAbs < m := by
        have hlt1 : maxC + 1 < 2 ^ (maxC + 1) := Nat.lt_two_pow_self
        have hle2 : 2 ^ (maxC + 1) ≤ m := Nat.pow_le_pow_right (by norm_num) hexp
        omega
      by_cases hc : 0 ≤ B.coord i
      · simp only [hc, decide_true, ↓reduceIte]
        have hltZ : B.coord i < (m : ℤ) := by omega
        exact Int.ediv_eq_zero_of_lt hc hltZ
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hneg : B.coord i < 0 := by omega
        have hge : -(m : ℤ) ≤ B.coord i := by omega
        have hrew : B.coord i = (m : ℤ) * (-1) + (B.coord i + (m : ℤ)) := by ring
        have hrem0 : 0 ≤ B.coord i + (m : ℤ) := by omega
        have hrem1 : B.coord i + (m : ℤ) < (m : ℤ) := by omega
        have hm0 : (m : ℤ) ≠ 0 := by omega
        conv_lhs => rw [hrew]
        rw [Int.mul_add_ediv_left _ _ hm0, Int.ediv_eq_zero_of_lt hrem0 hrem1, add_zero]
  · refine ⟨0, fun B hB ↦ absurd ⟨B, hB⟩ hne⟩

end DyadicBox

/-! ### Compressed dyadic tree (`out-degree ≤ 2^d`, `size ≤ 2 |F| + 1`) -/

/-- Compressed `d`-dimensional dyadic tree: each node holds a `DyadicBox d`, a flag `inFam`
recording whether this box belongs to the indexed family `F`, and at most `2^d` child subtrees
lying in pairwise distinct sub-orthants of `box`. -/
inductive DyadicTree (d : ℕ) where
  | node (box : DyadicBox d) (inFam : Bool) (children : List (DyadicTree d))

namespace DyadicTree

variable {d : ℕ}

/-- Root dyadic box of the tree. -/
@[expose] def box : DyadicTree d → DyadicBox d
  | node b _ _ => b

/-- Whether the root box belongs to the indexed family. -/
@[expose] def inFam : DyadicTree d → Bool
  | node _ f _ => f

/-- Immediate children of the root node. -/
@[expose] def children : DyadicTree d → List (DyadicTree d)
  | node _ _ cs => cs

/-- Total number of nodes in the compressed dyadic tree. -/
def size : DyadicTree d → ℕ
  | node _ _ cs => 1 + (cs.map size).sum

theorem size_pos (T : DyadicTree d) : 0 < T.size := by
  cases T; simp [size]

theorem size_eq (T : DyadicTree d) : T.size = 1 + (T.children.map size).sum := by
  cases T; simp [size, children]

theorem box_node (b : DyadicBox d) (f : Bool) (cs : List (DyadicTree d)) :
    (node b f cs).box = b := by rfl

theorem children_node (b : DyadicBox d) (f : Bool) (cs : List (DyadicTree d)) :
    (node b f cs).children = cs := by rfl

theorem inFam_node (b : DyadicBox d) (f : Bool) (cs : List (DyadicTree d)) :
    (node b f cs).inFam = f := by rfl

theorem size_child_lt {b : DyadicBox d} {f : Bool} {cs : List (DyadicTree d)}
    {c : DyadicTree d} (hc : c ∈ cs) : c.size < (node b f cs).size := by
  have hle : c.size ≤ (cs.map size).sum := List.le_sum_of_mem (List.mem_map_of_mem hc)
  simp only [size]; omega

/-- Set of all family-marked boxes stored in `T`. -/
def famBoxes : DyadicTree d → Set (DyadicBox d)
  | node b f cs => (if f then {b} else ∅) ∪ ⋃ c ∈ cs, famBoxes c

theorem mem_famBoxes_iff {T : DyadicTree d} {B : DyadicBox d} :
    B ∈ T.famBoxes ↔ (T.inFam = true ∧ B = T.box) ∨ ∃ c ∈ T.children, B ∈ c.famBoxes := by
  cases T with
  | node b f cs =>
    cases f <;> simp [famBoxes, inFam, box, children]

/-- Structural validity of a compressed dyadic tree: every child strictly refines `box`, distinct
children occupy distinct sub-orthants of `box` (bounding out-degree by `2^d`), and children are
recursively valid. -/
def IsValid : DyadicTree d → Prop
  | node b _ cs =>
      (∀ c ∈ cs, c.box.strictSubbox b ∧ IsValid c) ∧
      cs.Pairwise fun c₁ c₂ ↦ DyadicBox.subOrthant b c₁.box ≠ DyadicBox.subOrthant b c₂.box

theorem isValid_node_iff {b : DyadicBox d} {f : Bool} {cs : List (DyadicTree d)} :
    (node b f cs).IsValid ↔ (∀ c ∈ cs, c.box.strictSubbox b ∧ c.IsValid) ∧
      cs.Pairwise fun c₁ c₂ ↦ DyadicBox.subOrthant b c₁.box ≠ DyadicBox.subOrthant b c₂.box := by
  conv_lhs => unfold IsValid

theorem IsValid.children_valid {T : DyadicTree d} (hval : T.IsValid) :
    ∀ c ∈ T.children, c.box.strictSubbox T.box ∧ c.IsValid := by
  cases T with | node b f cs => unfold IsValid at hval; exact hval.1

theorem IsValid.children_pairwise {T : DyadicTree d} (hval : T.IsValid) :
    T.children.Pairwise fun c₁ c₂ ↦
      DyadicBox.subOrthant T.box c₁.box ≠ DyadicBox.subOrthant T.box c₂.box := by
  cases T with | node b f cs => unfold IsValid at hval; exact hval.2

theorem children_length_le {T : DyadicTree d} (hval : T.IsValid) :
    T.children.length ≤ 2 ^ d := by
  cases T with
  | node b f cs =>
    unfold IsValid at hval
    rcases hval with ⟨_, hpw⟩
    have hnodup : (cs.map fun c ↦ DyadicBox.subOrthant b c.box).Nodup :=
      List.pairwise_map.mpr hpw
    calc cs.length = (cs.map fun c ↦ DyadicBox.subOrthant b c.box).length := by simp
      _ ≤ Fintype.card (Fin d → Bool) := hnodup.length_le_card
      _ = 2 ^ d := by simp [Fintype.card_pi]

theorem mem_of_mem_famBoxes {T : DyadicTree d} (hval : T.IsValid) {B : DyadicBox d}
    (hB : B ∈ T.famBoxes) : B.subbox T.box := by
  match T with
  | node b f cs =>
    unfold IsValid at hval
    unfold famBoxes at hB
    rcases hB with hroot | hch
    · split_ifs at hroot with hf
      · rw [Set.mem_singleton_iff.mp hroot]; exact DyadicBox.subbox_refl b
      · exact False.elim hroot
    · simp only [Set.mem_iUnion] at hch
      obtain ⟨c, hc, hBc⟩ := hch
      have ⟨hsub, hcval⟩ := hval.1 c hc
      exact DyadicBox.subbox_trans (mem_of_mem_famBoxes hcval hBc) ⟨hsub.1.le, hsub.2⟩

/-- Insert a dyadic box `B` (assumed `B.subbox T.box`) into a compressed dyadic tree `T`,
marking it as a family box and adding at most 2 nodes. -/
def insert (B : DyadicBox d) : DyadicTree d → DyadicTree d
  | node b f cs =>
    if B = b then node b true cs
    else node b f (insertList B b cs)
where
  insertList (B b : DyadicBox d) : List (DyadicTree d) → List (DyadicTree d)
    | [] => [node B true []]
    | c :: rest =>
      if DyadicBox.subOrthant b c.box = DyadicBox.subOrthant b B then
        if B.subbox c.box then insert B c :: rest
        else if c.box.subbox B then node B true [c] :: rest
        else
          let L := DyadicBox.lca b B c.box
          node L false [node B true [], c] :: rest
      else c :: insertList B b rest

theorem insert_box (B : DyadicBox d) (T : DyadicTree d) : (insert B T).box = T.box := by
  cases T with
  | node b f cs =>
    unfold insert; split_ifs <;> rfl

theorem insert_size_le (B : DyadicBox d) (T : DyadicTree d) :
    (insert B T).size ≤ T.size + 2 := by
  match T with
  | node b f cs =>
    unfold insert
    split_ifs with hEq
    · simp [size]
    · suffices hlist : ∀ l : List (DyadicTree d),
          (∀ c ∈ l, (insert B c).size ≤ c.size + 2) →
          ((insert.insertList B b l).map size).sum ≤ (l.map size).sum + 2 by
        have ih_cs : ∀ c ∈ cs, (insert B c).size ≤ c.size + 2 := fun c hc ↦
          insert_size_le B c
        have h := hlist cs ih_cs
        simp only [size]; omega
      intro l
      induction l with
      | nil => intro _; simp [insert.insertList, size]
      | cons c rest ih =>
        intro hall
        unfold insert.insertList
        split_ifs with ho hsub1 hsub2
        · have hc := hall c List.mem_cons_self
          simp only [List.map_cons, List.sum_cons]; omega
        · simp only [List.map_cons, List.sum_cons, size, List.map_nil, List.sum_nil]; omega
        · simp only [List.map_cons, List.sum_cons, size, List.map_nil, List.sum_nil]; omega
        · have hrest := ih fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
          simp only [List.map_cons, List.sum_cons]; omega
termination_by T.size
decreasing_by exact size_child_lt hc

theorem insert_valid {B : DyadicBox d} {T : DyadicTree d} (hval : T.IsValid)
    (hsub : B.subbox T.box) :
    (insert B T).IsValid ∧ (insert B T).famBoxes = {B} ∪ T.famBoxes := by
  match T with
  | node b f cs =>
    unfold IsValid at hval
    rcases hval with ⟨hch, hpw⟩
    unfold insert
    by_cases hEq : B = b
    · subst hEq
      simp only [↓reduceIte, famBoxes]
      refine ⟨by unfold IsValid; exact ⟨hch, hpw⟩, ?_⟩
      ext X; cases f <;> simp
    · simp only [hEq, ↓reduceIte]
      have hBstrict : B.strictSubbox b := DyadicBox.strictSubbox_of_subbox_of_ne hsub hEq
      have hlist : ∀ l : List (DyadicTree d),
          (∀ c ∈ l, c.box.strictSubbox b ∧ IsValid c) →
          (l.Pairwise fun c₁ c₂ ↦ DyadicBox.subOrthant b c₁.box ≠ DyadicBox.subOrthant b c₂.box) →
          (∀ c ∈ l, ∀ hcsub : B.subbox c.box,
            (insert B c).IsValid ∧ (insert B c).famBoxes = {B} ∪ c.famBoxes) →
          (∀ c ∈ insert.insertList B b l, c.box.strictSubbox b ∧ IsValid c) ∧
          ((insert.insertList B b l).Pairwise fun c₁ c₂ ↦
            DyadicBox.subOrthant b c₁.box ≠ DyadicBox.subOrthant b c₂.box) ∧
          (⋃ c ∈ insert.insertList B b l, c.famBoxes) = {B} ∪ (⋃ c ∈ l, c.famBoxes) := by
        intro l
        induction l with
        | nil =>
          intro _ _ _
          refine ⟨?_, ?_, ?_⟩
          · intro c hc
            rw [insert.insertList, List.mem_singleton] at hc; subst hc
            exact ⟨hBstrict, by
              unfold IsValid; exact ⟨fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩⟩
          · simp [insert.insertList]
          · simp [insert.insertList, famBoxes]
        | cons c rest ih =>
          intro hch' hpw' hrec
          have ⟨hc_strict, hc_val⟩ := hch' c List.mem_cons_self
          have ⟨hc_ne_rest, hrest_pw⟩ := List.pairwise_cons.mp hpw'
          have hrest_ch : ∀ x ∈ rest, x.box.strictSubbox b ∧ IsValid x := fun x hx ↦
            hch' x (List.mem_cons_of_mem _ hx)
          unfold insert.insertList
          by_cases ho : DyadicBox.subOrthant b c.box = DyadicBox.subOrthant b B
          · simp only [ho, ↓reduceIte]
            by_cases hBc : B.subbox c.box
            · simp only [hBc, ↓reduceIte]
              have ⟨hins_val, hins_fam⟩ := hrec c List.mem_cons_self hBc
              have hins_box : (insert B c).box = c.box := insert_box B c
              refine ⟨?_, ?_, ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact ⟨hins_box ▸ hc_strict, hins_val⟩
                · exact hrest_ch x hx'
              · rw [List.pairwise_cons]
                exact ⟨fun x hx ↦ by rw [hins_box]; exact hc_ne_rest x hx, hrest_pw⟩
              · ext X
                simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, List.mem_cons,
                  exists_prop]
                constructor
                · rintro ⟨x, rfl | hx', hX⟩
                  · rw [hins_fam, Set.mem_union, Set.mem_singleton_iff] at hX
                    rcases hX with rfl | hXc
                    · exact Or.inl rfl
                    · exact Or.inr ⟨c, Or.inl rfl, hXc⟩
                  · exact Or.inr ⟨x, Or.inr hx', hX⟩
                · rintro (hXB | ⟨x, hxc | hx', hX⟩)
                  · rw [hXB]
                    exact ⟨insert B c, Or.inl rfl, by rw [hins_fam]; exact Or.inl rfl⟩
                  · rw [hxc] at hX
                    exact ⟨insert B c, Or.inl rfl, by rw [hins_fam]; exact Or.inr hX⟩
                  · exact ⟨x, Or.inr hx', hX⟩
            · simp only [hBc, ↓reduceIte]
              by_cases hcB : c.box.subbox B
              · simp only [hcB, ↓reduceIte]
                have hcB_strict : c.box.strictSubbox B :=
                  DyadicBox.strictSubbox_of_subbox_of_ne hcB fun heq ↦
                    hBc (heq ▸ DyadicBox.subbox_refl B)
                have hnode_val : (node B true [c]).IsValid := by
                  unfold IsValid
                  refine ⟨?_, List.pairwise_singleton _ _⟩
                  intro x hx
                  rw [List.mem_singleton] at hx; subst hx
                  exact ⟨hcB_strict, hc_val⟩
                refine ⟨?_, ?_, ?_⟩
                · intro x hx
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact ⟨hBstrict, hnode_val⟩
                  · exact hrest_ch x hx'
                · rw [List.pairwise_cons]
                  refine ⟨fun x hx ↦ ?_, hrest_pw⟩
                  change DyadicBox.subOrthant b B ≠ DyadicBox.subOrthant b x.box
                  rw [← ho]; exact hc_ne_rest x hx
                · ext X
                  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, List.mem_cons,
                    exists_prop]
                  constructor
                  · rintro ⟨x, rfl | hx', hX⟩
                    · simp only [famBoxes, ↓reduceIte, Set.mem_union, Set.mem_singleton_iff,
                        Set.mem_iUnion, List.mem_singleton, exists_prop, exists_eq_left] at hX
                      rcases hX with rfl | hXc
                      · exact Or.inl rfl
                      · exact Or.inr ⟨c, Or.inl rfl, hXc⟩
                    · exact Or.inr ⟨x, Or.inr hx', hX⟩
                  · rintro (hXB | ⟨x, hxc | hx', hX⟩)
                    · rw [hXB]; exact ⟨node B true [c], Or.inl rfl, by simp [famBoxes]⟩
                    · rw [hxc] at hX; exact ⟨node B true [c], Or.inl rfl, by simp [famBoxes, hX]⟩
                    · exact ⟨x, Or.inr hx', hX⟩
              · simp only [hcB, ↓reduceIte]
                have ⟨hBL, hcL, hLb, hso_ne⟩ := DyadicBox.lca_spec hBstrict hc_strict ⟨hBc, hcB⟩
                have hLb_strict : (DyadicBox.lca b B c.box).strictSubbox b := by
                  refine DyadicBox.strictSubbox_of_subbox_of_ne hLb fun hEqL ↦ ?_
                  rw [hEqL] at hso_ne
                  exact hso_ne ho.symm
                have hLo : DyadicBox.subOrthant b (DyadicBox.lca b B c.box) =
                    DyadicBox.subOrthant b B :=
                  (DyadicBox.subOrthant_eq_of_subbox ⟨hBL.1.le, hBL.2⟩ hLb_strict).symm
                have hLnode_val :
                    (node (DyadicBox.lca b B c.box) false [node B true [], c]).IsValid := by
                  unfold IsValid
                  refine ⟨?_, ?_⟩
                  · intro x hx
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · exact ⟨hBL, by
                        unfold IsValid
                        exact ⟨fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩⟩
                    · rw [List.mem_singleton] at hx'; subst hx'
                      exact ⟨hcL, hc_val⟩
                  · rw [List.pairwise_cons]
                    refine ⟨fun x hx ↦ ?_, List.pairwise_singleton _ _⟩
                    rw [List.mem_singleton] at hx; subst hx
                    exact hso_ne
                refine ⟨?_, ?_, ?_⟩
                · intro x hx
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact ⟨hLb_strict, hLnode_val⟩
                  · exact hrest_ch x hx'
                · rw [List.pairwise_cons]
                  refine ⟨fun x hx ↦ ?_, hrest_pw⟩
                  change DyadicBox.subOrthant b (DyadicBox.lca b B c.box) ≠
                    DyadicBox.subOrthant b x.box
                  rw [hLo, ← ho]; exact hc_ne_rest x hx
                · ext X
                  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, List.mem_cons,
                    exists_prop]
                  constructor
                  · rintro ⟨x, rfl | hx', hX⟩
                    · simp only [famBoxes, Bool.false_eq_true, ↓reduceIte, Set.empty_union,
                        Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false,
                        exists_prop] at hX
                      rcases hX with ⟨y, hy1 | hy2, hY⟩
                      · rw [hy1] at hY
                        simp only [famBoxes, ↓reduceIte, Set.mem_union, Set.mem_singleton_iff,
                          Set.mem_iUnion, List.not_mem_nil] at hY
                        rcases hY with hXB | ⟨_, hfalse, _⟩
                        · exact Or.inl hXB
                        · exact False.elim hfalse
                      · rw [hy2] at hY
                        exact Or.inr ⟨c, Or.inl rfl, hY⟩
                    · exact Or.inr ⟨x, Or.inr hx', hX⟩
                  · rintro (hXB | ⟨x, hxc | hx', hX⟩)
                    · rw [hXB]
                      refine ⟨node (DyadicBox.lca b B c.box) false [node B true [], c],
                        Or.inl rfl, ?_⟩
                      simp [famBoxes]
                    · rw [hxc] at hX
                      refine ⟨node (DyadicBox.lca b B c.box) false [node B true [], c],
                        Or.inl rfl, ?_⟩
                      simp [famBoxes, hX]
                    · exact ⟨x, Or.inr hx', hX⟩
          · simp only [ho, ↓reduceIte]
            have ⟨hins_ch, hins_pw, hins_fam⟩ := ih hrest_ch hrest_pw fun x hx hsubx ↦
              hrec x (List.mem_cons_of_mem _ hx) hsubx
            have hso_mem : ∀ (l' : List (DyadicTree d)),
                (∀ y ∈ l', y.box.strictSubbox b) →
                ∀ x ∈ insert.insertList B b l',
                  DyadicBox.subOrthant b x.box = DyadicBox.subOrthant b B ∨
                    ∃ y ∈ l', DyadicBox.subOrthant b x.box = DyadicBox.subOrthant b y.box := by
              intro l'
              induction l' with
              | nil =>
                intro _ x hx
                rw [insert.insertList, List.mem_singleton] at hx; subst hx
                exact Or.inl rfl
              | cons y ys ihy =>
                intro hl' x hx
                have hy_strict : y.box.strictSubbox b := hl' y List.mem_cons_self
                have hys_strict : ∀ z ∈ ys, z.box.strictSubbox b := fun z hz ↦
                  hl' z (List.mem_cons_of_mem _ hz)
                unfold insert.insertList at hx
                split_ifs at hx with hyo hBy hyB
                · rcases List.mem_cons.mp hx with rfl | hx'
                  · rw [insert_box]; exact Or.inl hyo
                  · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx', rfl⟩
                · rcases List.mem_cons.mp hx with rfl | hx'
                  · exact Or.inl rfl
                  · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx', rfl⟩
                · rcases List.mem_cons.mp hx with rfl | hx'
                  · have ⟨hBL, _, hLb, hso_ne⟩ :=
                      DyadicBox.lca_spec hBstrict hy_strict ⟨hBy, hyB⟩
                    have hLb_strict : (DyadicBox.lca b B y.box).strictSubbox b := by
                      refine DyadicBox.strictSubbox_of_subbox_of_ne hLb fun hEqL ↦ ?_
                      rw [hEqL] at hso_ne
                      exact hso_ne hyo.symm
                    exact Or.inl
                      (DyadicBox.subOrthant_eq_of_subbox ⟨hBL.1.le, hBL.2⟩ hLb_strict).symm
                  · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx', rfl⟩
                · rcases List.mem_cons.mp hx with rfl | hx'
                  · exact Or.inr ⟨x, List.mem_cons_self, rfl⟩
                  · rcases ihy hys_strict x hx' with h1 | ⟨z, hz, h2⟩
                    · exact Or.inl h1
                    · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, h2⟩
            refine ⟨?_, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨hc_strict, hc_val⟩
              · exact hins_ch x hx'
            · rw [List.pairwise_cons]
              refine ⟨fun x hx ↦ ?_, hins_pw⟩
              rcases hso_mem rest (fun y hy ↦ (hrest_ch y hy).1) x hx with h1 | ⟨y, hy, h2⟩
              · rw [h1]; exact ho
              · rw [h2]; exact hc_ne_rest y hy
            · ext X
              simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, List.mem_cons,
                exists_prop]
              have hfam_iff : (∃ x ∈ insert.insertList B b rest, X ∈ x.famBoxes) ↔
                  X = B ∨ ∃ x ∈ rest, X ∈ x.famBoxes := by
                have := Set.ext_iff.mp hins_fam X
                simpa only [Set.mem_iUnion, Set.mem_union, Set.mem_singleton_iff, exists_prop]
                  using this
              constructor
              · rintro ⟨x, rfl | hx', hX⟩
                · exact Or.inr ⟨x, Or.inl rfl, hX⟩
                · rcases hfam_iff.mp ⟨x, hx', hX⟩ with rfl | ⟨y, hy, hY⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨y, Or.inr hy, hY⟩
              · rintro (rfl | ⟨x, rfl | hx', hX⟩)
                · obtain ⟨y, hy, hY⟩ := hfam_iff.mpr (Or.inl rfl)
                  exact ⟨y, Or.inr hy, hY⟩
                · exact ⟨x, Or.inl rfl, hX⟩
                · obtain ⟨y, hy, hY⟩ := hfam_iff.mpr (Or.inr ⟨x, hx', hX⟩)
                  exact ⟨y, Or.inr hy, hY⟩
      have hres := hlist cs hch hpw fun c hc hcsub ↦ insert_valid (hch c hc).2 hcsub
      refine ⟨by unfold IsValid; exact ⟨hres.1, hres.2.1⟩, ?_⟩
      simp only [famBoxes, hres.2.2]
      ext X; cases f <;> simp only [↓reduceIte, Bool.false_eq_true, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_empty_iff_false] <;> tauto
termination_by T.size
decreasing_by exact size_child_lt hc

/-- Build a compressed dyadic tree from a list of subboxes of root box `R`. -/
def buildFromList (R : DyadicBox d) (L : List (DyadicBox d)) : DyadicTree d :=
  L.foldl (fun T B ↦ insert B T) (node R false [])

theorem buildFromList_spec (R : DyadicBox d) (L : List (DyadicBox d))
    (hsub : ∀ B ∈ L, B.subbox R) :
    let T := buildFromList R L
    T.IsValid ∧ T.box = R ∧ T.famBoxes = { B | B ∈ L } ∧ T.size ≤ 2 * L.length + 1 := by
  have hgen : ∀ (L : List (DyadicBox d)) (T₀ : DyadicTree d),
      T₀.IsValid → T₀.box = R → (∀ B ∈ L, B.subbox R) →
      let T := L.foldl (fun acc B ↦ insert B acc) T₀
      T.IsValid ∧ T.box = R ∧ T.famBoxes = T₀.famBoxes ∪ { B | B ∈ L } ∧
        T.size ≤ T₀.size + 2 * L.length := by
    intro L
    induction L with
    | nil =>
      intro T₀ hval hbox _
      exact ⟨hval, hbox, by simp, by simp⟩
    | cons B rest ih =>
      intro T₀ hval hbox hsub'
      have hB : B.subbox T₀.box := hbox.symm ▸ hsub' B List.mem_cons_self
      have ⟨hins_val, hins_fam⟩ := insert_valid hval hB
      have hins_box : (insert B T₀).box = R := (insert_box B T₀).trans hbox
      have hins_sz : (insert B T₀).size ≤ T₀.size + 2 := insert_size_le B T₀
      have hrec := ih (insert B T₀) hins_val hins_box fun X hX ↦
        hsub' X (List.mem_cons_of_mem _ hX)
      simp only [List.foldl_cons, List.length_cons]
      refine ⟨hrec.1, hrec.2.1, ?_, by have := hrec.2.2.2; omega⟩
      rw [hrec.2.2.1, hins_fam]
      ext X
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons]
      tauto
  have hinit_val : (node R false []).IsValid := by
    unfold IsValid
    exact ⟨fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
  have hres := hgen L (node R false []) hinit_val rfl hsub
  simp only [buildFromList]
  refine ⟨hres.1, hres.2.1, ?_, ?_⟩
  · simpa [famBoxes] using hres.2.2.1
  · have hsz := hres.2.2.2; simp only [size, List.map_nil, List.sum_nil, add_zero] at hsz; omega

/-- Build a compressed dyadic tree from a finite set `F` of subboxes of root box `R`. -/
noncomputable def buildFromFinset (R : DyadicBox d) (F : Finset (DyadicBox d)) : DyadicTree d :=
  buildFromList R F.toList

theorem buildFromFinset_spec (R : DyadicBox d) (F : Finset (DyadicBox d))
    (hsub : ∀ B ∈ F, B.subbox R) :
    let T := buildFromFinset R F
    T.IsValid ∧ T.box = R ∧ T.famBoxes = (F : Set (DyadicBox d)) ∧ T.size ≤ 2 * F.card + 1 := by
  have h := buildFromList_spec R F.toList fun B hB ↦ hsub B (Finset.mem_toList.mp hB)
  simp only [buildFromFinset]
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · rw [h.2.2.1]; ext B; simp [Finset.mem_toList]
  · simpa [Finset.length_toList] using h.2.2.2

/-! ### Centroid extraction and hierarchical point location (`O((2^d + 1) log N)`) -/

/-- Exact deepest-box specification in a box set `S` for query point `x`. -/
def IsDeepestIn (S : Set (DyadicBox d)) (x : EuclideanSpace ℝ (Fin d)) :
    Option (DyadicBox d) → Prop
  | none => ∀ B ∈ S, ¬ B.mem x
  | some B => B ∈ S ∧ B.mem x ∧ ∀ B' ∈ S, B'.mem x → B.scale ≤ B'.scale

theorem isDeepestIn_none_iff {S : Set (DyadicBox d)} {x : EuclideanSpace ℝ (Fin d)} :
    IsDeepestIn S x none ↔ ∀ B ∈ S, ¬ B.mem x := by rfl

theorem isDeepestIn_some_iff {S : Set (DyadicBox d)} {x : EuclideanSpace ℝ (Fin d)}
    {B : DyadicBox d} :
    IsDeepestIn S x (some B) ↔ B ∈ S ∧ B.mem x ∧ ∀ B' ∈ S, B'.mem x → B.scale ≤ B'.scale := by rfl

/-- Singleton-or-empty set associated with an ancestor box option. -/
def ancSet : Option (DyadicBox d) → Set (DyadicBox d)
  | none => ∅
  | some A => {A}

theorem ancSet_none : ancSet (d := d) none = ∅ := by rfl

theorem ancSet_some (A : DyadicBox d) : ancSet (some A) = {A} := by rfl

/-- Update the deepest family ancestor when descending through node `(b, f)`. -/
def bestBox (b : DyadicBox d) (f : Bool) (anc : Option (DyadicBox d)) : Option (DyadicBox d) :=
  if f then some b else anc

/-- Heavy-subtree centroid extraction: returns `(U, uBest, rem)` where `U` is a centroid subtree
with `2 * U.size > N` and every child of `U` having `2 * c.size ≤ N`, `uBest` is the deepest
family box containing `U.box`, and `rem` is `T \ U` (of size `≤ N / 2`). -/
def extractCentroid (N : ℕ) (anc : Option (DyadicBox d)) :
    DyadicTree d → DyadicTree d × Option (DyadicBox d) × Option (DyadicTree d)
  | node b f cs =>
    let uAns := bestBox b f anc
    match pickHeavy N uAns cs with
    | none => (node b f cs, uAns, none)
    | some (U, uBest, cs') => (U, uBest, some (node b f cs'))
where
  pickHeavy (N : ℕ) (uAns : Option (DyadicBox d)) :
      List (DyadicTree d) →
        Option (DyadicTree d × Option (DyadicBox d) × List (DyadicTree d))
    | [] => none
    | c :: rest =>
      if N < 2 * c.size then
        let res := extractCentroid N uAns c
        match res.2.2 with
        | none => some (res.1, res.2.1, rest)
        | some c' => some (res.1, res.2.1, c' :: rest)
      else
        match pickHeavy N uAns rest with
        | none => none
        | some (U, uBest, rest') => some (U, uBest, c :: rest')

/-- Full specification of heavy-subtree centroid extraction. -/
theorem extractCentroid_spec (N : ℕ) (anc : Option (DyadicBox d)) (T : DyadicTree d)
    (hval : T.IsValid) (hbig : N < 2 * T.size)
    (hanc : ∀ A, anc = some A → T.box.strictSubbox A) :
    let res := extractCentroid N anc T
    let U := res.1
    let uBest := res.2.1
    let rem := res.2.2
    U.IsValid ∧ U.box.subbox T.box ∧ N < 2 * U.size ∧
    (∀ c ∈ U.children, 2 * c.size ≤ N) ∧
    (∀ A, uBest = some A → U.box.subbox A) ∧
    (∀ x, U.box.mem x →
      IsDeepestIn (ancSet anc ∪ { B ∈ T.famBoxes | U.box.subbox B }) x uBest) ∧
    match rem with
    | none => U = T ∧ uBest = bestBox T.box T.inFam anc
    | some T' =>
      T'.IsValid ∧ T'.box = T.box ∧ T'.size + U.size = T.size ∧
      T.famBoxes = U.famBoxes ∪ T'.famBoxes ∧
      (∀ B ∈ T'.famBoxes, ∀ x, U.box.mem x → B.mem x → U.box.strictSubbox B) := by
  match T with
  | node b f cs =>
    unfold IsValid at hval
    rcases hval with ⟨hch, hpw⟩
    set uAns := bestBox b f anc
    have huAns_anc : ∀ c ∈ cs, ∀ A, uAns = some A → c.box.strictSubbox A := by
      intro c hc A hA
      have hc_strict := (hch c hc).1
      cases f with
      | true =>
        simp only [uAns, bestBox, ↓reduceIte, Option.some.injEq] at hA
        exact hA ▸ hc_strict
      | false =>
        simp only [uAns, bestBox, Bool.false_eq_true, ↓reduceIte] at hA
        have hbA := hanc A hA
        exact ⟨lt_trans hc_strict.1 hbA.1,
          (DyadicBox.subbox_trans ⟨hc_strict.1.le, hc_strict.2⟩ ⟨hbA.1.le, hbA.2⟩).2⟩
    have huAns_self : ∀ A, uAns = some A → b.subbox A := by
      intro A hA
      cases f with
      | true =>
        simp only [uAns, bestBox, ↓reduceIte, Option.some.injEq] at hA
        exact hA ▸ DyadicBox.subbox_refl b
      | false =>
        simp only [uAns, bestBox, Bool.false_eq_true, ↓reduceIte] at hA
        have hbA := hanc A hA
        exact ⟨hbA.1.le, hbA.2⟩
    have hpick : ∀ l : List (DyadicTree d),
        (∀ c ∈ l, c.box.strictSubbox b ∧ IsValid c) →
        (l.Pairwise fun c₁ c₂ ↦ DyadicBox.subOrthant b c₁.box ≠ DyadicBox.subOrthant b c₂.box) →
        (∀ c ∈ l, N < 2 * c.size →
          let res := extractCentroid N uAns c
          res.1.IsValid ∧ res.1.box.subbox c.box ∧ N < 2 * res.1.size ∧
          (∀ ch ∈ res.1.children, 2 * ch.size ≤ N) ∧
          (∀ A, res.2.1 = some A → res.1.box.subbox A) ∧
          (∀ x, res.1.box.mem x →
            IsDeepestIn (ancSet uAns ∪ { B ∈ c.famBoxes | res.1.box.subbox B }) x res.2.1) ∧
          match res.2.2 with
          | none => res.1 = c ∧ res.2.1 = bestBox c.box c.inFam uAns
          | some c' =>
            c'.IsValid ∧ c'.box = c.box ∧ c'.size + res.1.size = c.size ∧
            c.famBoxes = res.1.famBoxes ∪ c'.famBoxes ∧
            (∀ B ∈ c'.famBoxes, ∀ x, res.1.box.mem x → B.mem x → res.1.box.strictSubbox B)) →
        match extractCentroid.pickHeavy N uAns l with
        | none => ∀ c ∈ l, 2 * c.size ≤ N
        | some (U, uBest, l') =>
          U.IsValid ∧ U.box.strictSubbox b ∧ N < 2 * U.size ∧
          (∀ ch ∈ U.children, 2 * ch.size ≤ N) ∧
          (∀ A, uBest = some A → U.box.subbox A) ∧
          (∀ c ∈ l', c.box.strictSubbox b ∧ IsValid c) ∧
          (l'.Pairwise fun c₁ c₂ ↦ DyadicBox.subOrthant b c₁.box ≠ DyadicBox.subOrthant b c₂.box) ∧
          (l'.map size).sum + U.size = (l.map size).sum ∧
          (⋃ c ∈ l, c.famBoxes) = U.famBoxes ∪ (⋃ c ∈ l', c.famBoxes) ∧
          (∀ c ∈ l', ∀ B ∈ c.famBoxes, ∀ x, U.box.mem x → B.mem x → U.box.strictSubbox B) ∧
          (∀ x, U.box.mem x →
            IsDeepestIn (ancSet uAns ∪ { B ∈ ⋃ c ∈ l, c.famBoxes | U.box.subbox B }) x uBest) ∧
          (∃ y ∈ l, U.box.subbox y.box) ∧
          (∀ x ∈ l', ∃ y ∈ l, x.box = y.box) := by
      intro l
      induction l with
      | nil =>
        intro _ _ _; simp [extractCentroid.pickHeavy]
      | cons c rest ih =>
        intro hch' hpw' hrec
        have ⟨hc_strict, hc_val⟩ := hch' c List.mem_cons_self
        have ⟨hc_ne_rest, hrest_pw⟩ := List.pairwise_cons.mp hpw'
        have hrest_ch : ∀ x ∈ rest, x.box.strictSubbox b ∧ IsValid x := fun x hx ↦
          hch' x (List.mem_cons_of_mem _ hx)
        unfold extractCentroid.pickHeavy
        by_cases hbigc : N < 2 * c.size
        · simp only [hbigc, ↓reduceIte]
          have hrc := hrec c List.mem_cons_self hbigc
          set U := (extractCentroid N uAns c).1
          set uBest := (extractCentroid N uAns c).2.1
          have hUb : U.box.strictSubbox b :=
            ⟨lt_of_le_of_lt hrc.2.1.1 hc_strict.1,
              (DyadicBox.subbox_trans hrc.2.1 ⟨hc_strict.1.le, hc_strict.2⟩).2⟩
          have hdisj_rest : ∀ y ∈ rest, ∀ B ∈ y.famBoxes, ∀ x, U.box.mem x → ¬ B.mem x := by
            intro y hy B hBy x hxU hxB
            have hy_strict := (hrest_ch y hy).1
            have hy_val := (hrest_ch y hy).2
            have hB_sub_y := mem_of_mem_famBoxes hy_val hBy
            have hU_sub_c := hrc.2.1
            have hx_c : c.box.mem x := DyadicBox.mem_of_subbox hU_sub_c hxU
            have hx_y : y.box.mem x := DyadicBox.mem_of_subbox hB_sub_y hxB
            exact DyadicBox.subOrthant_ne_disjoint hc_strict hy_strict (hc_ne_rest y hy) x
              ⟨hx_c, hx_y⟩
          have hset_eq : ∀ x, U.box.mem x →
              { B ∈ ⋃ y ∈ c :: rest, y.famBoxes | U.box.subbox B } =
                { B ∈ c.famBoxes | U.box.subbox B } := by
            intro x hxU
            ext B
            simp only [Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_cons, exists_prop]
            constructor
            · rintro ⟨⟨y, rfl | hy, hBy⟩, hUB⟩
              · exact ⟨hBy, hUB⟩
              · exact absurd (DyadicBox.mem_of_subbox hUB hxU) (hdisj_rest y hy B hBy x hxU)
            · rintro ⟨hBc, hUB⟩
              exact ⟨⟨c, Or.inl rfl, hBc⟩, hUB⟩
          cases hrem : (extractCentroid N uAns c).2.2 with
          | none =>
            have hrem_spec := hrc.2.2.2.2.2.2
            rw [hrem] at hrem_spec
            have hUc : U = c := hrem_spec.1
            refine ⟨hrc.1, hUb, hrc.2.2.1, hrc.2.2.2.1, hrc.2.2.2.2.1, hrest_ch, hrest_pw, ?_,
              ?_, ?_, fun x hxU ↦ by rw [hset_eq x hxU]; exact hrc.2.2.2.2.2.1 x hxU,
              ⟨c, List.mem_cons_self, hrc.2.1⟩,
              fun x hx ↦ ⟨x, List.mem_cons_of_mem _ hx, rfl⟩⟩
            · simp only [List.map_cons, List.sum_cons, hUc]; omega
            · ext X; simp [hUc, Set.mem_union]
            · intro y hy B hBy x hxU hxB
              exact absurd hxB (hdisj_rest y hy B hBy x hxU)
          | some c' =>
            have hrem_spec := hrc.2.2.2.2.2.2
            rw [hrem] at hrem_spec
            rcases hrem_spec with ⟨hc'_val, hc'_box, hc'_sz, hc'_fam, hc'_disj⟩
            refine ⟨hrc.1, hUb, hrc.2.2.1, hrc.2.2.2.1, hrc.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_,
              fun x hxU ↦ by rw [hset_eq x hxU]; exact hrc.2.2.2.2.2.1 x hxU,
              ⟨c, List.mem_cons_self, hrc.2.1⟩, ?_⟩
            · intro y hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact ⟨hc'_box ▸ hc_strict, hc'_val⟩
              · exact hrest_ch y hy'
            · rw [List.pairwise_cons]
              exact ⟨fun y hy ↦ by rw [hc'_box]; exact hc_ne_rest y hy, hrest_pw⟩
            · have hUsz : U.size = (extractCentroid N uAns c).1.size := rfl
              simp only [List.map_cons, List.sum_cons]; omega
            · ext X
              simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union, exists_prop]
              constructor
              · rintro ⟨y, rfl | hy, hX⟩
                · rw [hc'_fam] at hX
                  rcases hX with hU | hc'
                  · exact Or.inl hU
                  · exact Or.inr ⟨c', Or.inl rfl, hc'⟩
                · exact Or.inr ⟨y, Or.inr hy, hX⟩
              · rintro (hU | ⟨y, rfl | hy, hX⟩)
                · exact ⟨c, Or.inl rfl, by rw [hc'_fam]; exact Or.inl hU⟩
                · exact ⟨c, Or.inl rfl, by rw [hc'_fam]; exact Or.inr hX⟩
                · exact ⟨y, Or.inr hy, hX⟩
            · intro y hy B hBy x hxU hxB
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hc'_disj B hBy x hxU hxB
              · exact absurd hxB (hdisj_rest y hy' B hBy x hxU)
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨c, List.mem_cons_self, hc'_box⟩
              · exact ⟨x, List.mem_cons_of_mem _ hx', rfl⟩
        · simp only [hbigc, ↓reduceIte]
          have hih := ih hrest_ch hrest_pw fun y hy hbigy ↦
            hrec y (List.mem_cons_of_mem _ hy) hbigy
          cases hpr : extractCentroid.pickHeavy N uAns rest with
          | none =>
            rw [hpr] at hih
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · omega
            · exact hih y hy'
          | some triple =>
            rcases triple with ⟨U, uBest, rest'⟩
            rw [hpr] at hih
            rcases hih with ⟨hUval, hUb, hUbig, hUch, huBest, hrest'_ch, hrest'_pw, hsz, hfam,
              hdisj', hdeep, ⟨y₀, hy₀, hUy₀⟩, hrest'_box⟩
            have hUc_disj : ∀ B ∈ c.famBoxes, ∀ x, U.box.mem x → ¬ B.mem x := by
              intro B hBc x hxU hxB
              have hxc : c.box.mem x := DyadicBox.mem_of_subbox (mem_of_mem_famBoxes hc_val hBc) hxB
              have hxy₀ : y₀.box.mem x := DyadicBox.mem_of_subbox hUy₀ hxU
              exact DyadicBox.subOrthant_ne_disjoint hc_strict (hrest_ch y₀ hy₀).1
                (hc_ne_rest y₀ hy₀) x ⟨hxc, hxy₀⟩
            refine ⟨hUval, hUb, hUbig, hUch, huBest, ?_, ?_, ?_, ?_, ?_, ?_,
              ⟨y₀, List.mem_cons_of_mem _ hy₀, hUy₀⟩, ?_⟩
            · intro y hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact ⟨hc_strict, hc_val⟩
              · exact hrest'_ch y hy'
            · rw [List.pairwise_cons]
              refine ⟨fun y hy ↦ ?_, hrest'_pw⟩
              obtain ⟨z, hz, hyz⟩ := hrest'_box y hy
              rw [hyz]; exact hc_ne_rest z hz
            · simp only [List.map_cons, List.sum_cons]; omega
            · ext X
              simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union, exists_prop]
              have hfam_iff : (∃ y ∈ rest, X ∈ y.famBoxes) ↔
                  X ∈ U.famBoxes ∨ ∃ y ∈ rest', X ∈ y.famBoxes := by
                have := Set.ext_iff.mp hfam X
                simpa only [Set.mem_iUnion, Set.mem_union, exists_prop] using this
              constructor
              · rintro ⟨y, rfl | hy, hX⟩
                · exact Or.inr ⟨y, Or.inl rfl, hX⟩
                · rcases hfam_iff.mp ⟨y, hy, hX⟩ with hU | ⟨z, hz, hZ⟩
                  · exact Or.inl hU
                  · exact Or.inr ⟨z, Or.inr hz, hZ⟩
              · rintro (hU | ⟨y, rfl | hy, hX⟩)
                · obtain ⟨z, hz, hZ⟩ := hfam_iff.mpr (Or.inl hU)
                  exact ⟨z, Or.inr hz, hZ⟩
                · exact ⟨y, Or.inl rfl, hX⟩
                · obtain ⟨z, hz, hZ⟩ := hfam_iff.mpr (Or.inr ⟨y, hy, hX⟩)
                  exact ⟨z, Or.inr hz, hZ⟩
            · intro y hy B hBy x hxU hxB
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact absurd hxB (hUc_disj B hBy x hxU)
              · exact hdisj' y hy' B hBy x hxU hxB
            · intro x hxU
              have hset : { B ∈ ⋃ y ∈ c :: rest, y.famBoxes | U.box.subbox B } =
                  { B ∈ ⋃ y ∈ rest, y.famBoxes | U.box.subbox B } := by
                ext B
                simp only [Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_cons, exists_prop]
                constructor
                · rintro ⟨⟨y, rfl | hy, hBy⟩, hUB⟩
                  · exact absurd (DyadicBox.mem_of_subbox hUB hxU) (hUc_disj B hBy x hxU)
                  · exact ⟨⟨y, hy, hBy⟩, hUB⟩
                · rintro ⟨⟨y, hy, hBy⟩, hUB⟩
                  exact ⟨⟨y, Or.inr hy, hBy⟩, hUB⟩
              rw [hset]
              exact hdeep x hxU
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨x, List.mem_cons_self, rfl⟩
              · obtain ⟨z, hz, hxz⟩ := hrest'_box x hx'
                exact ⟨z, List.mem_cons_of_mem _ hz, hxz⟩
    have hres := hpick cs hch hpw fun c hc hbigc ↦
      extractCentroid_spec N uAns c (hch c hc).2 hbigc (huAns_anc c hc)
    dsimp only [extractCentroid]
    dsimp only [uAns] at hres huAns_self ⊢
    cases hpc : extractCentroid.pickHeavy N (bestBox b f anc) cs with
    | none =>
      dsimp only
      rw [hpc] at hres
      refine ⟨by unfold IsValid; exact ⟨hch, hpw⟩, DyadicBox.subbox_refl b, hbig, hres, huAns_self,
        ?_, rfl, rfl⟩
      intro x hxb
      dsimp only [box] at hxb ⊢
      have hset_eq : ancSet anc ∪ { B ∈ (node b f cs).famBoxes | b.subbox B } =
          ancSet anc ∪ (if f then {b} else ∅) := by
        ext B
        simp only [Set.mem_union, Set.mem_ofPred_eq, famBoxes, Set.mem_iUnion, exists_prop]
        constructor
        · rintro (hA | ⟨hbf | ⟨c, hc, hBc⟩, hbB⟩)
          · exact Or.inl hA
          · exact Or.inr hbf
          · exfalso
            have hc_strict := (hch c hc).1
            have hBc_sub := mem_of_mem_famBoxes (hch c hc).2 hBc
            have hlt : B.scale < b.scale := lt_of_le_of_lt hBc_sub.1 hc_strict.1
            have hle : b.scale ≤ B.scale := hbB.1
            omega
        · rintro (hA | hbf)
          · exact Or.inl hA
          · refine Or.inr ⟨Or.inl hbf, ?_⟩
            split_ifs at hbf with hf
            · rw [Set.mem_singleton_iff.mp hbf]; exact DyadicBox.subbox_refl b
            · exact False.elim hbf
      rw [hset_eq]
      cases f with
      | true =>
        simp only [bestBox, ↓reduceIte, IsDeepestIn, Set.mem_union, Set.mem_singleton_iff]
        refine ⟨Or.inr trivial, hxb, fun B' hB' _ ↦ ?_⟩
        rcases hB' with hA | rfl
        · cases hanc_eq : anc with
          | none => simp [hanc_eq, ancSet] at hA
          | some A =>
            simp only [hanc_eq, ancSet, Set.mem_singleton_iff] at hA
            exact (hanc B' (hA ▸ hanc_eq)).1.le
        · exact le_rfl
      | false =>
        simp only [bestBox, Bool.false_eq_true, ↓reduceIte, Set.union_empty]
        cases hanc_eq : anc with
        | none => simp [ancSet, IsDeepestIn]
        | some A =>
          simp only [ancSet, IsDeepestIn, Set.mem_singleton_iff]
          have hbA := hanc A hanc_eq
          exact ⟨trivial, DyadicBox.mem_of_subbox ⟨hbA.1.le, hbA.2⟩ hxb, fun _ h _ ↦ h ▸ le_rfl⟩
    | some triple =>
      rcases triple with ⟨U, uBest, cs'⟩
      dsimp only
      rw [hpc] at hres
      rcases hres with ⟨hUval, hUb, hUbig, hUch, huBest, hcs'_ch, hcs'_pw, hsz, hfam, hdisj', hdeep,
        -, -⟩
      refine ⟨hUval, ⟨hUb.1.le, hUb.2⟩, hUbig, hUch, huBest, ?_,
        by unfold IsValid; exact ⟨hcs'_ch, hcs'_pw⟩, rfl, ?_, ?_, ?_⟩
      · intro x hxU
        have hxb : b.mem x := DyadicBox.mem_of_subbox ⟨hUb.1.le, hUb.2⟩ hxU
        have hd := hdeep x hxU
        -- Relate `ancSet anc ∪ { B ∈ (node b f cs).famBoxes | U.box.subbox B }` to
        -- `ancSet (bestBox b f anc) ∪ { B ∈ ⋃ c ∈ cs, c.famBoxes | U.box.subbox B }`!
        have hsub_iff : ancSet anc ∪ { B ∈ (node b f cs).famBoxes | U.box.subbox B } =
            (if f then ancSet anc ∪ {b} else ancSet anc) ∪
              { B ∈ ⋃ c ∈ cs, c.famBoxes | U.box.subbox B } := by
          ext B
          simp only [Set.mem_union, Set.mem_ofPred_eq, famBoxes]
          cases f with
          | true =>
            simp only [↓reduceIte, Set.mem_union, Set.mem_singleton_iff]
            constructor
            · rintro (hA | ⟨rfl | hcs, hUB⟩)
              · exact Or.inl (Or.inl hA)
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr ⟨hcs, hUB⟩
            · rintro ((hA | rfl) | ⟨hcs, hUB⟩)
              · exact Or.inl hA
              · exact Or.inr ⟨Or.inl rfl, ⟨hUb.1.le, hUb.2⟩⟩
              · exact Or.inr ⟨Or.inr hcs, hUB⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_empty_iff_false, false_or]
        rw [hsub_iff]
        cases f with
        | false =>
          simpa only [bestBox, Bool.false_eq_true, ↓reduceIte] using hd
        | true =>
          simp only [bestBox, ↓reduceIte, ancSet] at hd
          cases hu : uBest with
          | none =>
            rw [hu] at hd
            exact absurd hxb (hd b (Or.inl rfl))
          | some B₀ =>
            rw [hu] at hd
            rcases hd with ⟨hB₀_mem, hB₀_x, hB₀_min⟩
            refine ⟨?_, hB₀_x, fun B' hB' hB'x ↦ ?_⟩
            · rcases hB₀_mem with rfl | hcs
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr hcs
            · rcases hB' with (hA | rfl) | hcs
              · cases hanc_eq : anc with
                | none => simp [hanc_eq, ancSet] at hA
                | some A =>
                  simp only [hanc_eq, ancSet, Set.mem_singleton_iff] at hA
                  have hb_le_A : b.scale ≤ B'.scale := (hanc B' (hA ▸ hanc_eq)).1.le
                  have hB₀_le_b : B₀.scale ≤ b.scale := hB₀_min b (Or.inl rfl) hxb
                  exact le_trans hB₀_le_b hb_le_A
              · exact hB₀_min B' (Or.inl rfl) hxb
              · exact hB₀_min B' (Or.inr hcs) hB'x
      · simp only [size]; omega
      · simp only [famBoxes, hfam]; ext X; simp [Set.mem_union]; tauto
      · intro B hB x hxU hxB
        unfold famBoxes at hB
        rcases hB with hbf | hcs'
        · split_ifs at hbf with hf
          · rw [Set.mem_singleton_iff.mp hbf]; exact hUb
          · exact False.elim hbf
        · simp only [Set.mem_iUnion] at hcs'
          obtain ⟨c, hc, hBc⟩ := hcs'
          exact hdisj' c hc B hBc x hxU hxB
termination_by T.size
decreasing_by exact size_child_lt hc

end DyadicTree

end Papers.arxiv_2407_19304

