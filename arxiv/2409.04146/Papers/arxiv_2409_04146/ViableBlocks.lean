module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Clare, Chi-Kwong Li, Edward Poon,
   Eric Swartz, "Noncommutative distances on graphs: An explicit approach via Birkhoff-James
   orthogonality", arXiv:2409.04146, https://arxiv.org/abs/2409.04146v1, DOI:
   https://doi.org/10.1016/j.geomphys.2025.105483. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04146.PathWeights

/-!
# Viable Block Decompositions, Operator Norms, and Refinement Monotonicity

Formalizes maximal nonzero runs, block matrices `T_k(z)` and `L_k(z)`,
block operator-norm bounds, viable vectors, explicit
even/odd viable witnesses, and refinement monotonicity from
Clare--Li--Poon--Swartz (`arXiv:2409.04146v1`, Section 3).

## Main declarations

- `Papers.arxiv_2409_04146.IsNonzeroRun`, `Papers.arxiv_2409_04146.nonzeroBlocks`,
  `Papers.arxiv_2409_04146.blockTMatrix`, `Papers.arxiv_2409_04146.blockLMatrix`,
  `Papers.arxiv_2409_04146.blockValue`, `Papers.arxiv_2409_04146.viableBlockSum`
- `Papers.arxiv_2409_04146.l2_opNorm_blockTMatrix_le`,
  `Papers.arxiv_2409_04146.l2_opNorm_pathTMatrix_le_of_forall_blocks`,
  `Papers.arxiv_2409_04146.l2_opNorm_pathTMatrix_le_one_iff_blocks`
- `Papers.arxiv_2409_04146.HasNoIsolatedZero`, `Papers.arxiv_2409_04146.IsViable`,
  `Papers.arxiv_2409_04146.sum_eq_viableBlockSum_of_isViable`,
  `Papers.arxiv_2409_04146.isViable_evenWitness`, `Papers.arxiv_2409_04146.isViable_oddWitness`,
  `Papers.arxiv_2409_04146.exists_isViable`, `Papers.arxiv_2409_04146.prop_refine`

## Source correspondence

Corresponds to `NC_distance_arxiv_v1.tex` (`arXiv:2409.04146v1`),
Section `\label{sect:path}`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2409_04146

section CommonHelpers

private lemma sum_univ_eq_ite_add_ite {m : ℕ} (f : Fin m → ℝ)
    (p q : Prop) [Decidable p] [Decidable q] (a : p → Fin m) (b : q → Fin m)
    (hne : ∀ hp hq, a hp ≠ b hq) (h0 : ∀ k : Fin m, (∀ hp, k ≠ a hp) → (∀ hq, k ≠ b hq) → f k = 0) :
    ∑ k : Fin m, f k = (if hp : p then f (a hp) else 0) + (if hq : q then f (b hq) else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, ↓reduceDIte, zero_add, add_zero]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a hp)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨(hne hp hq).symm, Finset.mem_univ (b hq)⟩),
      Finset.sum_eq_zero, add_zero]
    exact fun k hk ↦ h0 k (fun _ ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1)
      (fun _ ↦ (Finset.mem_erase.mp hk).1)
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a hp)), Finset.sum_eq_zero, add_zero]
    exact fun k hk ↦ h0 k (fun _ ↦ (Finset.mem_erase.mp hk).1) (fun h ↦ absurd h hq)
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (b hq)), Finset.sum_eq_zero, add_zero]
    exact fun k hk ↦ h0 k (fun h ↦ absurd h hp) (fun _ ↦ (Finset.mem_erase.mp hk).1)
  · exact Finset.sum_eq_zero fun k _ ↦ h0 k (fun h ↦ absurd h hp) (fun h ↦ absurd h hq)

private lemma sum_map_interval {m : ℕ} (M : List (ℕ × ℕ)) (off : ℕ)
    (hM : M.Pairwise (fun p q ↦ p.2 + off < q.1)) (f : Fin m → ℝ) :
    (M.map fun p ↦ ∑ k : Fin m, if p.1 ≤ k.1 ∧ k.1 ≤ p.2 + off then f k else 0).sum =
    ∑ k : Fin m, if ∃ p ∈ M, p.1 ≤ k.1 ∧ k.1 ≤ p.2 + off then f k else 0 := by
  induction M with
  | nil => simp
  | cons p tl ih =>
    rw [List.pairwise_cons] at hM
    rw [List.map_cons, List.sum_cons, ih hM.2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hp : p.1 ≤ k.1 ∧ k.1 ≤ p.2 + off
    · have hnot : ¬ ∃ q ∈ tl, q.1 ≤ k.1 ∧ k.1 ≤ q.2 + off := by
        rintro ⟨q, hq, hq1, _⟩; have := hM.1 q hq; omega
      simp [hp, hnot]
    · by_cases htl : ∃ q ∈ tl, q.1 ≤ k.1 ∧ k.1 ≤ q.2 + off <;> simp [hp, htl]

private lemma sum_ite_interval_eq_fin {m a b len : ℕ} (hlen : a + len = b + 1) (hbm : b < m)
    (f : Fin m → ℝ) :
    (∑ k : Fin m, if a ≤ k.1 ∧ k.1 ≤ b then f k else 0) = ∑ j : Fin len, f ⟨a + j.1, by omega⟩ := by
  rw [← Finset.sum_filter_of_ne (p := fun k : Fin m ↦ a ≤ k.1 ∧ k.1 ≤ b)
    (fun k _ hk ↦ by by_contra hnot; exact hk (ite_eq_right_iff.mpr fun h ↦ absurd h hnot))]
  refine Finset.sum_bij (fun k hk ↦ ⟨k.1 - a, by have := (Finset.mem_filter.mp hk).2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun k₁ hk₁ k₂ hk₂ h ↦ Fin.ext (by
      have := (Finset.mem_filter.mp hk₁).2; have := (Finset.mem_filter.mp hk₂).2
      have := congrArg Fin.val h; dsimp at this; omega))
    (fun j _ ↦ ⟨⟨a + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      Fin.ext (by dsimp; omega)⟩)
    (fun k hk ↦ by
      have h := (Finset.mem_filter.mp hk).2
      simp only [h, and_self, ↓reduceIte]; exact congrArg f (Fin.ext (by dsimp; omega)))

private lemma fin_ext_mul3 {m₁ m₂ : ℕ} (f g : Fin m₁ → ℝ) (h : Fin m₂ → ℝ)
    {i₁ i₂ : Fin m₁} {j₁ j₂ : Fin m₂} (hi : i₁.1 = i₂.1) (hj : j₁.1 = j₂.1) :
    f i₁ * g i₁ * h j₁ = f i₂ * g i₂ * h j₂ := by
  cases Fin.ext hi; cases Fin.ext hj; rfl

end CommonHelpers

/-! ### 1. Nonzero Runs, Block Matrices, and Block Values -/

section NonzeroRuns

/-- Maximal contiguous nonzero run `[a, b]` (0-indexed) in `z : Fin (n - 1) → ℝ`. -/
def IsNonzeroRun {n : ℕ} (z : Fin (n - 1) → ℝ) (a b : ℕ) : Prop :=
  a ≤ b ∧ b < n - 1 ∧ (∀ i : Fin (n - 1), a ≤ i.1 → i.1 ≤ b → z i ≠ 0) ∧
    (0 < a → ∀ ha : a - 1 < n - 1, z ⟨a - 1, ha⟩ = 0) ∧ (∀ h : b + 1 < n - 1, z ⟨b + 1, h⟩ = 0)

/-- Definitional expansion of `IsNonzeroRun`. -/
theorem isNonzeroRun_def {n : ℕ} (z : Fin (n - 1) → ℝ) (a b : ℕ) :
    IsNonzeroRun z a b = (a ≤ b ∧ b < n - 1 ∧ (∀ i : Fin (n - 1), a ≤ i.1 → i.1 ≤ b → z i ≠ 0) ∧
    (0 < a → ∀ ha : a - 1 < n - 1, z ⟨a - 1, ha⟩ = 0) ∧
    (∀ h : b + 1 < n - 1, z ⟨b + 1, h⟩ = 0)) := by rfl

/-- Characterization of `IsNonzeroRun`. -/
theorem isNonzeroRun_iff {n : ℕ} (z : Fin (n - 1) → ℝ) (a b : ℕ) :
    IsNonzeroRun z a b ↔ a ≤ b ∧ b < n - 1 ∧ (∀ i : Fin (n - 1), a ≤ i.1 → i.1 ≤ b → z i ≠ 0) ∧
    (0 < a → ∀ ha : a - 1 < n - 1, z ⟨a - 1, ha⟩ = 0) ∧
    (∀ h : b + 1 < n - 1, z ⟨b + 1, h⟩ = 0) := Iff.rfl

/-- Edge-weight slice `(d_a, ..., d_b)` corresponding to the contiguous block `[a, b]`. -/
def blockWeights {n : ℕ} (d : Fin (n - 1) → ℝ) (a b : ℕ) (hab : a ≤ b) (hbn : b < n - 1) :
    Fin (b - a + 1) → ℝ :=
  sliceEdgeWeights d a (b - a + 1) (by omega)

/-- Definitional expansion of `blockWeights`. -/
theorem blockWeights_def {n : ℕ} (d : Fin (n - 1) → ℝ) (a b : ℕ) (hab : a ≤ b) (hbn : b < n - 1) :
    blockWeights d a b hab hbn = sliceEdgeWeights d a (b - a + 1) (by omega) := by rfl

@[simp, grind =]
theorem blockWeights_apply {n : ℕ} (d : Fin (n - 1) → ℝ) (a b : ℕ) (hab : a ≤ b) (hbn : b < n - 1)
    (i : Fin (b - a + 1)) : blockWeights d a b hab hbn i = d ⟨a + i.1, by omega⟩ :=
  sliceEdgeWeights_apply d a (b - a + 1) (by omega) i

/-- Subvector `(z_a, ..., z_b)` corresponding to the contiguous block `[a, b]`. -/
def blockSubvec {n : ℕ} (z : Fin (n - 1) → ℝ) (a b : ℕ) (hab : a ≤ b) (hbn : b < n - 1) :
    Fin (b - a + 1) → ℝ :=
  sliceEdgeWeights z a (b - a + 1) (by omega)

/-- Definitional expansion of `blockSubvec`. -/
theorem blockSubvec_def {n : ℕ} (z : Fin (n - 1) → ℝ) (a b : ℕ) (hab : a ≤ b) (hbn : b < n - 1) :
    blockSubvec z a b hab hbn = sliceEdgeWeights z a (b - a + 1) (by omega) := by rfl

@[simp, grind =]
theorem blockSubvec_apply {n : ℕ} (z : Fin (n - 1) → ℝ) (a b : ℕ) (hab : a ≤ b) (hbn : b < n - 1)
    (i : Fin (b - a + 1)) : blockSubvec z a b hab hbn i = z ⟨a + i.1, by omega⟩ :=
  sliceEdgeWeights_apply z a (b - a + 1) (by omega) i

/-- Reduced lower-bidiagonal block matrix `T_k(z) = T(f_k, u_k)` on `[a, b]`. -/
def blockTMatrix {n : ℕ} (d z : Fin (n - 1) → ℝ) (a b : ℕ) (hab : a ≤ b) (hbn : b < n - 1) :
    Matrix (Fin ((b - a + 2 + 1) / 2)) (Fin ((b - a + 2) / 2)) ℝ :=
  pathTMatrix (b - a + 2) (blockWeights d a b hab hbn) (blockSubvec z a b hab hbn)

/-- Definitional expansion of `blockTMatrix`. -/
theorem blockTMatrix_def {n : ℕ} (d z : Fin (n - 1) → ℝ) (a b : ℕ) (hab : a ≤ b) (hbn : b < n - 1) :
    blockTMatrix d z a b hab hbn =
    pathTMatrix (b - a + 2) (blockWeights d a b hab hbn) (blockSubvec z a b hab hbn) := by rfl

/-- Symmetric tridiagonal block matrix `L_k(z) = L(f_k, u_k)` on `[a, b]`. -/
def blockLMatrix {n : ℕ} (d z : Fin (n - 1) → ℝ) (a b : ℕ) (hab : a ≤ b) (hbn : b < n - 1) :
    Matrix (Fin (b - a + 2)) (Fin (b - a + 2)) ℝ :=
  pathLMatrix (b - a + 2) (blockWeights d a b hab hbn) (blockSubvec z a b hab hbn)

/-- Definitional expansion of `blockLMatrix`. -/
theorem blockLMatrix_def {n : ℕ} (d z : Fin (n - 1) → ℝ) (a b : ℕ) (hab : a ≤ b) (hbn : b < n - 1) :
    blockLMatrix d z a b hab hbn =
    pathLMatrix (b - a + 2) (blockWeights d a b hab hbn) (blockSubvec z a b hab hbn) := by rfl

/-- Block value `‖μ(f_k)‖ * ‖ν(f_k)‖ / d_a` associated with the contiguous block `[a, b]`. -/
noncomputable def blockValue {n : ℕ} (d : Fin (n - 1) → ℝ) (a b : ℕ) (hab : a ≤ b)
    (hbn : b < n - 1) : ℝ :=
  ‖WithLp.toLp 2 (pathMu (b - a + 2) (blockWeights d a b hab hbn))‖ *
    ‖WithLp.toLp 2 (pathNu (b - a + 2) (blockWeights d a b hab hbn))‖ / d ⟨a, by omega⟩

/-- Definitional expansion of `blockValue`. -/
theorem blockValue_def {n : ℕ} (d : Fin (n - 1) → ℝ) (a b : ℕ) (hab : a ≤ b) (hbn : b < n - 1) :
    blockValue d a b hab hbn = ‖WithLp.toLp 2 (pathMu (b - a + 2) (blockWeights d a b hab hbn))‖ *
    ‖WithLp.toLp 2 (pathNu (b - a + 2) (blockWeights d a b hab hbn))‖ / d ⟨a, by omega⟩ := by
  rfl

private def blocksRev (p : ℕ → Bool) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | m + 1 =>
    if p m then
      match blocksRev p m with
      | (a, b) :: tl => if b + 1 = m then (a, m) :: tl else (m, m) :: (a, b) :: tl
      | [] => [(m, m)]
    else blocksRev p m

private def IsBoolRun (m : ℕ) (p : ℕ → Bool) (a b : ℕ) : Prop :=
  a ≤ b ∧ b < m ∧ (∀ i, a ≤ i → i ≤ b → p i = true) ∧
    (0 < a → p (a - 1) = false) ∧ (b + 1 < m → p (b + 1) = false)

private lemma isBoolRun_trichotomy {m : ℕ} {p : ℕ → Bool} {a₁ b₁ a₂ b₂ : ℕ}
    (h1 : IsBoolRun m p a₁ b₁) (h2 : IsBoolRun m p a₂ b₂) :
    (a₁ = a₂ ∧ b₁ = b₂) ∨ b₁ + 1 < a₂ ∨ b₂ + 1 < a₁ := by
  rcases h1 with ⟨hab₁, _, hnz₁, hl₁, hr₁⟩; rcases h2 with ⟨hab₂, _, hnz₂, hl₂, hr₂⟩
  by_cases hlt : b₁ + 1 < a₂
  · exact Or.inr (Or.inl hlt)
  by_cases hgt : b₂ + 1 < a₁
  · exact Or.inr (Or.inr hgt)
  left
  have ha : a₁ = a₂ := by
    by_contra hne; rcases lt_or_gt_of_ne hne with _ | _
    · exact Bool.noConfusion ((hl₂ (by omega)).symm.trans (hnz₁ (a₂ - 1) (by omega) (by omega)))
    · exact Bool.noConfusion ((hl₁ (by omega)).symm.trans (hnz₂ (a₁ - 1) (by omega) (by omega)))
  subst ha; refine ⟨rfl, ?_⟩; by_contra hne; rcases lt_or_gt_of_ne hne with _ | _
  · exact Bool.noConfusion ((hr₁ (by omega)).symm.trans (hnz₂ (b₁ + 1) (by omega) (by omega)))
  · exact Bool.noConfusion ((hr₂ (by omega)).symm.trans (hnz₁ (b₂ + 1) (by omega) (by omega)))

private lemma blocksRev_all_false_of_nil (p : ℕ → Bool) :
    ∀ m, blocksRev p m = [] → ∀ i < m, p i = false
  | 0, _, _, hi => by omega
  | m + 1, hnil, i, hi => by
    cases hpm : p m
    · simp only [blocksRev, hpm, Bool.false_eq_true, ↓reduceIte] at hnil
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact hpm
      · exact blocksRev_all_false_of_nil p m hnil i hlt
    · simp only [blocksRev, hpm, ↓reduceIte] at hnil
      split at hnil <;> [split at hnil <;> cases hnil; cases hnil]

private lemma blocksRev_sound_pairwise (p : ℕ → Bool) :
    ∀ m : ℕ, (∀ q ∈ blocksRev p m, IsBoolRun m p q.1 q.2) ∧
    (blocksRev p m).Pairwise (fun q₁ q₂ ↦ q₂.2 + 1 < q₁.1) := by
  intro m; induction m with
  | zero => exact ⟨fun _ h ↦ (by cases h), List.Pairwise.nil⟩
  | succ m ih =>
    obtain ⟨hs, hpw⟩ := ih; cases hpm : p m
    · rw [show blocksRev p (m + 1) = blocksRev p m by simp [blocksRev, hpm]]
      refine ⟨fun q hq ↦ ?_, hpw⟩; rcases hs q hq with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, by omega, h3, h4, fun hlt ↦ by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | h' <;> [exact hpm; exact h5 h']⟩
    · cases hcur : blocksRev p m with
      | nil =>
        rw [show blocksRev p (m + 1) = [(m, m)] by simp [blocksRev, hpm, hcur]]
        refine ⟨fun q hq ↦ ?_, List.pairwise_singleton _ _⟩; rw [List.mem_singleton.mp hq]
        exact ⟨le_rfl, by omega, fun i h1 h2 ↦ (show i = m by omega) ▸ hpm,
          fun hm ↦ blocksRev_all_false_of_nil p m hcur (m - 1) (by omega), fun _ ↦ by omega⟩
      | cons hd tl =>
        rcases hd with ⟨a, b⟩
        rcases hs (a, b) (hcur ▸ List.mem_cons_self) with ⟨hab, hbm', hnz, hl, hr⟩
        dsimp at hab hbm' hl hr; have hpw_cons := List.pairwise_cons.mp (hcur ▸ hpw)
        by_cases hbm : b + 1 = m
        · rw [show blocksRev p (m + 1) = (a, m) :: tl by simp [blocksRev, hpm, hcur, hbm]]
          refine ⟨fun q hq ↦ ?_, List.pairwise_cons.mpr hpw_cons⟩
          rcases List.mem_cons.mp hq with rfl | htl
          · exact ⟨by omega, by omega, fun i h1 h2 ↦ by
              rcases eq_or_lt_of_le h2 with rfl | _ <;> [exact hpm; exact hnz i h1 (by omega)],
              hl, fun _ ↦ by omega⟩
          · rcases hs q (hcur ▸ List.mem_cons_of_mem _ htl) with ⟨hq1, hq2, hq3, hq4, hq5⟩
            have := hpw_cons.1 q htl; exact ⟨hq1, by omega, hq3, hq4, fun hlt ↦ hq5 (by omega)⟩
        · rw [show blocksRev p (m + 1) = (m, m) :: (a, b) :: tl by simp [blocksRev, hpm, hcur, hbm]]
          have hpm1 : 0 < m → p (m - 1) = false := fun hm ↦ by
            rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm) with ⟨k, rfl⟩; cases hpk : p k
            · simp [hpk]
            · exfalso; simp only [blocksRev, hpk, ↓reduceIte] at hcur
              split at hcur <;> [split at hcur <;> simp only [List.cons.injEq,
              Prod.mk.injEq] at hcur;
                simp only [List.cons.injEq, Prod.mk.injEq] at hcur]
              all_goals exact hbm (congrArg (· + 1) hcur.1.2.symm)
          refine ⟨fun q hq ↦ ?_, List.pairwise_cons.mpr ⟨fun q hq ↦ by
            rcases List.mem_cons.mp hq with rfl | htl <;>
              [skip; have := hpw_cons.1 q htl] <;> dsimp <;> omega, hcur ▸ hpw⟩⟩
          rcases List.mem_cons.mp hq with rfl | htl
          · exact ⟨le_rfl, by omega, fun i h1 h2 ↦
            (show i = m by omega) ▸ hpm, hpm1, fun _ ↦ by omega⟩
          · rcases hs q (hcur ▸ htl) with ⟨hq1, hq2, hq3, hq4, hq5⟩
            have hq2lt : q.2 + 1 < m := by
              rcases List.mem_cons.mp htl with rfl | htl' <;>
                [skip; have := hpw_cons.1 q htl'] <;> dsimp at * <;> omega
            exact ⟨hq1, by omega, hq3, hq4, fun hlt ↦ hq5 (by omega)⟩

private lemma exists_mem_blocksRev_of_true (p : ℕ → Bool) :
    ∀ m i, i < m → p i = true → ∃ q ∈ blocksRev p m, q.1 ≤ i ∧ i ≤ q.2 := by
  intro m; induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro i hi hpi; cases hpm : p m
    · rw [show blocksRev p (m + 1) = blocksRev p m by simp [blocksRev, hpm]]
      have hne : i ≠ m := fun h ↦ by subst h; rw [hpm] at hpi; cases hpi
      exact ih i (by omega) hpi
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · cases hcur : blocksRev p i with
        | nil => simp [blocksRev, hpm, hcur]
        | cons hd tl =>
          rcases hd with ⟨a, b⟩; by_cases hbm : b + 1 = i
          · have := ((blocksRev_sound_pairwise p i).1 (a, b) (hcur ▸ List.mem_cons_self)).1
            dsimp at this; exact ⟨(a, i), by simp [blocksRev, hpm, hcur, hbm], by omega, le_rfl⟩
          · exact ⟨(i, i), by simp [blocksRev, hpm, hcur, hbm], le_rfl, le_rfl⟩
      · obtain ⟨q, hq, hq1, hq2⟩ := ih i hlt hpi; cases hcur : blocksRev p m with
        | nil => rw [hcur] at hq; cases hq
        | cons hd tl =>
          rcases hd with ⟨a, b⟩; rw [hcur] at hq; by_cases hbm : b + 1 = m
          · simp only [blocksRev, hpm, hcur, hbm, ↓reduceIte, List.mem_cons] at hq ⊢
            rcases hq with rfl | htl
            · exact ⟨(a, m), Or.inl rfl, hq1, by omega⟩
            · exact ⟨q, Or.inr htl, hq1, hq2⟩
          · simp only [blocksRev, hpm, hcur, hbm, ↓reduceIte]
            exact ⟨q, List.mem_cons_of_mem (m, m) hq, hq1, hq2⟩

private lemma blocksRev_props (p : ℕ → Bool) (m : ℕ) :
    (∀ q, q ∈ blocksRev p m ↔ IsBoolRun m p q.1 q.2) ∧
    (blocksRev p m).Pairwise (fun q₁ q₂ ↦ q₂.2 + 1 < q₁.1) := by
  obtain ⟨hs, hpw⟩ := blocksRev_sound_pairwise p m; refine ⟨fun q ↦ ⟨hs q, fun hr ↦ ?_⟩, hpw⟩
  rcases hr with ⟨hab, hbm, hnz, hl, hrt⟩
  obtain ⟨q', hq', hq'1, hq'2⟩ := exists_mem_blocksRev_of_true p m q.2 hbm (hnz q.2 hab le_rfl)
  rcases isBoolRun_trichotomy ⟨hab, hbm, hnz, hl, hrt⟩ (hs q' hq') with ⟨h1, h2⟩ | _ | _
  · obtain ⟨a', b'⟩ := q'; obtain ⟨a, b⟩ := q; dsimp at h1 h2; subst h1; subst h2; exact hq'
  · omega
  · omega

private noncomputable def nzIndicator {n : ℕ} (z : Fin (n - 1) → ℝ) (i : ℕ) : Bool :=
  if h : i < n - 1 then @decide (z ⟨i, h⟩ ≠ 0) (Classical.propDecidable _) else false

private lemma isBoolRun_nzIndicator_iff {n : ℕ} (z : Fin (n - 1) → ℝ) (a b : ℕ) :
    IsBoolRun (n - 1) (nzIndicator z) a b ↔ IsNonzeroRun z a b := by
  have ht : ∀ {i} (hi : i < n - 1), nzIndicator z i = true ↔ z ⟨i, hi⟩ ≠ 0 := fun hi ↦ by
    simp only [nzIndicator, hi, ↓reduceDIte, decide_eq_true_iff]
  have hf : ∀ {i} (hi : i < n - 1), nzIndicator z i = false ↔ z ⟨i, hi⟩ = 0 := fun hi ↦ by
    simp only [nzIndicator, hi, ↓reduceDIte, decide_eq_false_iff_not, not_not]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, fun i hi1 hi2 ↦ (ht i.2).mp (h3 i.1 hi1 hi2),
      fun ha hlt ↦ (hf hlt).mp (h4 ha), fun hlt ↦ (hf hlt).mp (h5 hlt)⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, fun i hi1 hi2 ↦ (ht (by omega)).mpr
        (h3 ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega)),
      fun ha ↦ (hf (by omega)).mpr (h4 ha (by omega)), fun hlt ↦ (hf hlt).mpr (h5 hlt)⟩⟩

private lemma isNonzeroRun_trichotomy {n : ℕ} {z : Fin (n - 1) → ℝ}
    {a₁ b₁ a₂ b₂ : ℕ} (h1 : IsNonzeroRun z a₁ b₁) (h2 : IsNonzeroRun z a₂ b₂) :
    (a₁ = a₂ ∧ b₁ = b₂) ∨ b₁ + 1 < a₂ ∨ b₂ + 1 < a₁ :=
  isBoolRun_trichotomy ((isBoolRun_nzIndicator_iff z a₁ b₁).mpr h1)
    ((isBoolRun_nzIndicator_iff z a₂ b₂).mpr h2)

/-- Recursive list of all maximal nonzero runs `(α_k, β_k)` of `z` in strictly increasing order. -/
noncomputable def nonzeroBlocks {n : ℕ} (z : Fin (n - 1) → ℝ) : List (ℕ × ℕ) :=
  (blocksRev (nzIndicator z) (n - 1)).reverse

/-- Membership characterization for `nonzeroBlocks`. -/
theorem mem_nonzeroBlocks_iff {n : ℕ} (z : Fin (n - 1) → ℝ) (a b : ℕ) :
    (a, b) ∈ nonzeroBlocks z ↔ IsNonzeroRun z a b := by
  rw [nonzeroBlocks, List.mem_reverse, (blocksRev_props (nzIndicator z) (n - 1)).1,
    isBoolRun_nzIndicator_iff]

private lemma pairwise_nonzeroBlocks {n : ℕ} (z : Fin (n - 1) → ℝ) :
    (nonzeroBlocks z).Pairwise (fun p q ↦ p.2 + 1 < q.1) := by
  rw [nonzeroBlocks, List.pairwise_reverse]; exact (blocksRev_props (nzIndicator z) (n - 1)).2

/-- The list `nonzeroBlocks z` contains no duplicate blocks. -/
theorem nodup_nonzeroBlocks {n : ℕ} (z : Fin (n - 1) → ℝ) : (nonzeroBlocks z).Nodup :=
  (pairwise_nonzeroBlocks z).imp_of_mem fun {p _} hp _ h hpq ↦ by
    subst hpq; have := ((mem_nonzeroBlocks_iff z p.1 p.2).mp hp).1; omega

/-- Any nonzero entry `z i ≠ 0` lies inside a maximal nonzero run `[a, b]` of `z`. -/
theorem exists_isNonzeroRun_of_ne_zero {n : ℕ} {z : Fin (n - 1) → ℝ}
    {i : Fin (n - 1)} (hi : z i ≠ 0) : ∃ a b, IsNonzeroRun z a b ∧ a ≤ i.1 ∧ i.1 ≤ b := by
  obtain ⟨q, hq, h1, h2⟩ := exists_mem_blocksRev_of_true (nzIndicator z) (n - 1) i.1 i.2
    (by simp only [nzIndicator, i.2, ↓reduceDIte, decide_eq_true_iff]; exact hi)
  exact ⟨q.1, q.2, (isBoolRun_nzIndicator_iff z q.1 q.2).mp
    ((blocksRev_sound_pairwise (nzIndicator z) (n - 1)).1 q hq), h1, h2⟩

/-- Total sum of `z` decomposed across its maximal nonzero runs `nonzeroBlocks z`. -/
theorem sum_eq_sum_nonzeroBlocks {n : ℕ} (z : Fin (n - 1) → ℝ) : ∑ i : Fin (n - 1), z i =
    ((nonzeroBlocks z).map fun p ↦
    ∑ i : Fin (n - 1), if p.1 ≤ i.1 ∧ i.1 ≤ p.2 then z i else 0).sum := by
  have h := sum_map_interval (nonzeroBlocks z) 0 ((pairwise_nonzeroBlocks z).imp fun h ↦ by omega) z
  simp only [add_zero] at h; rw [h]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hzi : z i = 0
  · simp [hzi]
  · obtain ⟨a, b, hr, ha, hb⟩ := exists_isNonzeroRun_of_ne_zero hzi
    have hex : ∃ p ∈ nonzeroBlocks z, p.1 ≤ i.1 ∧ i.1 ≤ p.2 :=
      ⟨(a, b), (mem_nonzeroBlocks_iff z a b).mpr hr, ha, hb⟩
    simp only [hex, ↓reduceIte]

/-- Sum of `blockValue` across all maximal nonzero runs of `z`. -/
noncomputable def viableBlockSum {n : ℕ} (d z : Fin (n - 1) → ℝ) : ℝ :=
  ((nonzeroBlocks z).map fun p ↦
    if h : p.1 ≤ p.2 ∧ p.2 < n - 1 then blockValue d p.1 p.2 h.1 h.2 else 0).sum

/-- Definitional expansion of `viableBlockSum`. -/
theorem viableBlockSum_def {n : ℕ} (d z : Fin (n - 1) → ℝ) : viableBlockSum d z =
    ((nonzeroBlocks z).map fun p ↦
    if h : p.1 ≤ p.2 ∧ p.2 < n - 1 then blockValue d p.1 p.2 h.1 h.2 else 0).sum := by rfl

end NonzeroRuns

/-! ### 2. Block Operator-Norm Decomposition -/

section BlockNorms

private lemma pathLMatrix_mulVec_apply {n : ℕ} (d z : Fin (n - 1) → ℝ) (v : Fin n → ℝ) (k : Fin n) :
    (pathLMatrix n d z *ᵥ v) k =
    (if h : 0 < k.1 then d ⟨k.1 - 1, by omega⟩ * z ⟨k.1 - 1, by omega⟩ * v ⟨k.1 - 1, by omega⟩
    else 0) +
    (if h : k.1 + 1 < n then d ⟨k.1, by omega⟩ * z ⟨k.1, by omega⟩ * v ⟨k.1 + 1, h⟩ else 0) := by
  simp only [mulVec, dotProduct]
  rw [sum_univ_eq_ite_add_ite (fun j ↦ pathLMatrix n d z k j * v j) (0 < k.1) (k.1 + 1 < n)
    (fun h ↦ ⟨k.1 - 1, by omega⟩) (fun h ↦ ⟨k.1 + 1, h⟩)
    (fun _ _ h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    (fun j h1 h2 ↦ by
      rcases eq_or_ne k j with rfl | hne
      · rw [pathLMatrix_apply_self, zero_mul]
      · rw [pathLMatrix_eq_zero_of_dist_gt_one d z hne
          (fun h ↦ h2 (by omega) (Fin.ext h.symm))
          (fun h ↦ h1 (by omega) (Fin.ext (by dsimp; omega))), zero_mul])]
  congr 1
  · refine dite_congr rfl (fun hL ↦ ?_) (fun _ ↦ rfl)
    have hp := pathLMatrix_apply_pred d z ⟨k.1 - 1, by omega⟩
    have hk : (⟨(⟨k.1 - 1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ : Fin n) = k :=
      Fin.ext (by dsimp; omega)
    rw [show pathLMatrix n d z k ⟨k.1 - 1, by omega⟩ =
      d ⟨k.1 - 1, by omega⟩ * z ⟨k.1 - 1, by omega⟩ by simpa only [hk] using hp]
  · refine dite_congr rfl (fun hR ↦ ?_) (fun _ ↦ rfl)
    rw [pathLMatrix_apply_succ d z ⟨k.1, by omega⟩]

private lemma pathLMatrix_mulVec_block_eq {n : ℕ} (d z : Fin (n - 1) → ℝ) {a b : ℕ}
    (hab : a ≤ b) (hbn : b < n - 1) (hr : IsNonzeroRun z a b) (v : Fin n → ℝ)
    (j : Fin (b - a + 2)) : (pathLMatrix n d z *ᵥ v) ⟨a + j.1, by omega⟩ =
    (blockLMatrix d z a b hab hbn *ᵥ fun t : Fin (b - a + 2) ↦ v ⟨a + t.1, by omega⟩) j := by
  rw [blockLMatrix_def, pathLMatrix_mulVec_apply, pathLMatrix_mulVec_apply]; congr 1
  · by_cases hj : 0 < j.1
    · simp only [hj, show 0 < a + j.1 by omega, ↓reduceDIte, blockWeights_apply, blockSubvec_apply]
      exact fin_ext_mul3 d z v (by dsimp; omega) (by dsimp; omega)
    · simp only [hj, ↓reduceDIte]; split_ifs with ha
      · simp [show z ⟨a + j.1 - 1, by omega⟩ = 0 by
          convert hr.2.2.2.1 (by omega) (by omega) using 2; exact Fin.ext (by dsimp; omega)]
      · rfl
  · by_cases hj : j.1 + 1 < b - a + 2
    · simp only [hj, show a + j.1 + 1 < n by omega, ↓reduceDIte, blockWeights_apply,
        blockSubvec_apply]
      exact fin_ext_mul3 d z v rfl (by dsimp; omega)
    · simp only [hj, ↓reduceDIte]; split_ifs with hbn'
      · simp [show z ⟨a + j.1, by omega⟩ = 0 by
          convert hr.2.2.2.2 (by omega) using 2; exact Fin.ext (by dsimp; omega)]
      · rfl

/-- Each block operator norm `‖blockTMatrix d z a b‖` is bounded by `‖pathTMatrix n d z‖`. -/
theorem l2_opNorm_blockTMatrix_le {n : ℕ} (d z : Fin (n - 1) → ℝ) {a b : ℕ}
    (hab : a ≤ b) (hbn : b < n - 1) (hr : IsNonzeroRun z a b) :
    ‖blockTMatrix d z a b hab hbn‖ ≤ ‖pathTMatrix n d z‖ := by
  rw [blockTMatrix_def, ← l2_opNorm_pathLMatrix_eq_l2_opNorm_pathTMatrix,
    ← blockLMatrix_def, ← l2_opNorm_pathLMatrix_eq_l2_opNorm_pathTMatrix, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k : Fin n ↦
    if h : a ≤ k.1 ∧ k.1 ≤ b + 1 then u ⟨k.1 - a, by omega⟩ else 0
  have hrestr : (fun t : Fin (b - a + 2) ↦ v.ofLp ⟨a + t.1, by omega⟩) = u.ofLp := by
    ext t; have h1 : a ≤ a + t.1 ∧ a + t.1 ≤ b + 1 := by have := t.2; omega
    change (if h : a ≤ a + t.1 ∧ a + t.1 ≤ b + 1 then u ⟨a + t.1 - a, by omega⟩ else 0) = u t
    simp only [h1]; exact congrArg u.ofLp (Fin.ext (by dsimp; omega))
  have hv_norm : ‖v‖ = ‖u‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      show ∑ k : Fin n, (v.ofLp k) ^ 2 = ∑ k : Fin n, if a ≤ k.1 ∧ k.1 ≤ b + 1 then
        (v.ofLp k) ^ 2 else 0 from Finset.sum_congr rfl fun k _ ↦ by
        by_cases h : a ≤ k.1 ∧ k.1 ≤ b + 1 <;> simp [v, h],
      sum_ite_interval_eq_fin (m := n) (a := a) (b := b + 1) (len := b - a + 2) (by omega)
        (by omega)]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ 2) (congrFun hrestr j)
  have hle_sq : ‖(blockLMatrix d z a b hab hbn).toEuclideanLin u‖ ^ 2 ≤
      ‖(pathLMatrix n d z).toEuclideanLin v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    calc ∑ j : Fin (b - a + 2), ((blockLMatrix d z a b hab hbn).toEuclideanLin u j) ^ 2
        = ∑ j : Fin (b - a + 2), ((pathLMatrix n d z).toEuclideanLin v ⟨a + j.1, by omega⟩) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by
            have heq := pathLMatrix_mulVec_block_eq d z hab hbn hr v.ofLp j
            rw [hrestr] at heq; exact congrArg (· ^ 2) heq.symm
      _ = ∑ k : Fin n, if a ≤ k.1 ∧ k.1 ≤ b + 1 then ((pathLMatrix n d z).toEuclideanLin v k) ^ 2
            else 0 := (sum_ite_interval_eq_fin (m := n) (a := a) (b := b + 1) (len := b - a + 2)
            (by omega) (by omega) (fun k ↦ ((pathLMatrix n d z).toEuclideanLin v k) ^ 2)).symm
      _ ≤ ∑ k : Fin n, ((pathLMatrix n d z).toEuclideanLin v k) ^ 2 :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
  calc ‖(blockLMatrix d z a b hab hbn).toEuclideanLin u‖ ≤ ‖(pathLMatrix n d z).toEuclideanLin v‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle_sq
    _ ≤ ‖pathLMatrix n d z‖ * ‖v‖ := by
        rw [Matrix.l2_opNorm_def]
        exact (LinearMap.toContinuousLinearMap (pathLMatrix n d z).toEuclideanLin).le_opNorm v
    _ = ‖pathLMatrix n d z‖ * ‖u‖ := by rw [hv_norm]

/-- If every block `blockTMatrix d z a b` has operator norm `≤ c` (`0 ≤ c`), then
`‖pathTMatrix n d z‖ ≤ c`. -/
theorem l2_opNorm_pathTMatrix_le_of_forall_blocks {n : ℕ} (d z : Fin (n - 1) → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ a b (hab : a ≤ b) (hbn : b < n - 1), IsNonzeroRun z a b →
    ‖blockTMatrix d z a b hab hbn‖ ≤ c) : ‖pathTMatrix n d z‖ ≤ c := by
  rw [← l2_opNorm_pathLMatrix_eq_l2_opNorm_pathTMatrix, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v ↦ ?_
  have hzero_out : ∀ k : Fin n, (¬ ∃ p ∈ nonzeroBlocks z, p.1 ≤ k.1 ∧ k.1 ≤ p.2 + 1) →
      ((pathLMatrix n d z).toEuclideanLin v k) ^ 2 = 0 := fun k hk ↦ by
    change ((pathLMatrix n d z *ᵥ v.ofLp) k) ^ 2 = 0; rw [pathLMatrix_mulVec_apply]
    have hkill : ∀ i : Fin (n - 1), (k.1 = i.1 ∨ k.1 = i.1 + 1) → z i = 0 := fun i hi ↦ by
      by_contra hnz; obtain ⟨a, b, hr, ha, hb⟩ := exists_isNonzeroRun_of_ne_zero hnz
      exact hk ⟨(a, b), (mem_nonzeroBlocks_iff z a b).mpr hr, by omega⟩
    have hL : (if hL : 0 < k.1 then d ⟨k.1 - 1, by omega⟩ * z ⟨k.1 - 1, by omega⟩ *
        v.ofLp ⟨k.1 - 1, by omega⟩ else 0) = 0 := by
      split_ifs with h1 <;> [simp [hkill ⟨k.1 - 1, by omega⟩ (Or.inr (by dsimp; omega))]; rfl]
    have hR : (if hR : k.1 + 1 < n then d ⟨k.1, by omega⟩ * z ⟨k.1, by omega⟩ *
        v.ofLp ⟨k.1 + 1, hR⟩ else 0) = 0 := by
      split_ifs with h1 <;> [simp [hkill ⟨k.1, by omega⟩ (Or.inl rfl)]; rfl]
    rw [hL, hR, add_zero, zero_pow two_ne_zero]
  have hblock_bound : ∀ p ∈ nonzeroBlocks z, (∑ k : Fin n, if p.1 ≤ k.1 ∧ k.1 ≤ p.2 + 1 then
          ((pathLMatrix n d z).toEuclideanLin v k) ^ 2 else 0) ≤
        c ^ 2 * (∑ k : Fin n, if p.1 ≤ k.1 ∧ k.1 ≤ p.2 + 1 then (v.ofLp k) ^ 2 else 0) := by
    intro p hp; have hr := (mem_nonzeroBlocks_iff z p.1 p.2).mp hp
    have hp1 : p.1 ≤ p.2 := hr.1; have hp2 : p.2 < n - 1 := hr.2.1
    let u : EuclideanSpace ℝ (Fin (p.2 - p.1 + 2)) :=
      WithLp.toLp 2 fun j ↦ v.ofLp ⟨p.1 + j.1, by omega⟩
    have hnormL : ‖blockLMatrix d z p.1 p.2 hp1 hp2‖ ≤ c := by
      rw [blockLMatrix_def, l2_opNorm_pathLMatrix_eq_l2_opNorm_pathTMatrix, ← blockTMatrix_def]
      exact h p.1 p.2 hp1 hp2 hr
    have hop : ‖(blockLMatrix d z p.1 p.2 hp1 hp2).toEuclideanLin u‖ ≤ c * ‖u‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hnormL (norm_nonneg u))
      rw [Matrix.l2_opNorm_def]; exact (LinearMap.toContinuousLinearMap
        (blockLMatrix d z p.1 p.2 hp1 hp2).toEuclideanLin).le_opNorm u
    rw [sum_ite_interval_eq_fin (m := n) (a := p.1) (b := p.2 + 1) (len := p.2 - p.1 + 2)
        (by omega) (by omega), sum_ite_interval_eq_fin (m := n) (a := p.1) (b := p.2 + 1)
        (len := p.2 - p.1 + 2) (by omega) (by omega), show ∑ j : Fin (p.2 - p.1 + 2),
        ((pathLMatrix n d z).toEuclideanLin v ⟨p.1 + j.1, by omega⟩) ^ 2 =
        ‖(blockLMatrix d z p.1 p.2 hp1 hp2).toEuclideanLin u‖ ^ 2 by
        rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun j _ ↦
          congrArg (· ^ 2) (pathLMatrix_mulVec_block_eq d z hp1 hp2 hr v.ofLp j),
      ← EuclideanSpace.real_norm_sq_eq u, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hop 2
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg v))).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
  change ∑ k : Fin n, ((pathLMatrix n d z).toEuclideanLin v k) ^ 2 ≤
    c ^ 2 * ∑ k : Fin n, (v.ofLp k) ^ 2
  calc ∑ k : Fin n, ((pathLMatrix n d z).toEuclideanLin v k) ^ 2
      = ((nonzeroBlocks z).map fun p ↦ ∑ k : Fin n, if p.1 ≤ k.1 ∧ k.1 ≤ p.2 + 1 then
          ((pathLMatrix n d z).toEuclideanLin v k) ^ 2 else 0).sum := by
        rw [sum_map_interval (nonzeroBlocks z) 1 (pairwise_nonzeroBlocks z)]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs with hk <;> [rfl; exact hzero_out k hk]
    _ ≤ ((nonzeroBlocks z).map fun p ↦ c ^ 2 * ∑ k : Fin n,
          if p.1 ≤ k.1 ∧ k.1 ≤ p.2 + 1 then (v.ofLp k) ^ 2 else 0).sum :=
        List.sum_le_sum fun p hp ↦ hblock_bound p hp
    _ = c ^ 2 * ((nonzeroBlocks z).map fun p ↦ ∑ k : Fin n,
          if p.1 ≤ k.1 ∧ k.1 ≤ p.2 + 1 then (v.ofLp k) ^ 2 else 0).sum := by
        rw [List.sum_map_mul_left]
    _ ≤ c ^ 2 * ∑ k : Fin n, (v.ofLp k) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
        rw [sum_map_interval (nonzeroBlocks z) 1 (pairwise_nonzeroBlocks z)]
        exact Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]

/-- `‖pathTMatrix n d z‖ ≤ 1` iff every maximal nonzero block `blockTMatrix d z a b` has operator
norm `≤ 1`. -/
theorem l2_opNorm_pathTMatrix_le_one_iff_blocks {n : ℕ} (d z : Fin (n - 1) → ℝ) :
    ‖pathTMatrix n d z‖ ≤ 1 ↔ ∀ a b (hab : a ≤ b) (hbn : b < n - 1), IsNonzeroRun z a b →
        ‖blockTMatrix d z a b hab hbn‖ ≤ 1 :=
  ⟨fun h _ _ hab hbn hr ↦ le_trans (l2_opNorm_blockTMatrix_le d z hab hbn hr) h,
    l2_opNorm_pathTMatrix_le_of_forall_blocks d z zero_le_one⟩

end BlockNorms

/-! ### 3. Viable Vectors, Sum Identity, and Explicit Witnesses -/

section Viability

/-- Support condition: `z` has nonzero endpoints (when `n ≥ 2`) and no two consecutive zero
entries. -/
def HasNoIsolatedZero {n : ℕ} (z : Fin (n - 1) → ℝ) : Prop :=
  (∀ h : 0 < n - 1, z ⟨0, h⟩ ≠ 0) ∧ (∀ h : 0 < n - 1, z ⟨n - 2, by omega⟩ ≠ 0) ∧
    (∀ i : ℕ, (hi : i + 1 < n - 1) → z ⟨i, by omega⟩ ≠ 0 ∨ z ⟨i + 1, hi⟩ ≠ 0)

/-- Definitional expansion of `HasNoIsolatedZero`. -/
theorem hasNoIsolatedZero_def {n : ℕ} (z : Fin (n - 1) → ℝ) :
    HasNoIsolatedZero z = ((∀ h : 0 < n - 1, z ⟨0, h⟩ ≠ 0) ∧
    (∀ h : 0 < n - 1, z ⟨n - 2, by omega⟩ ≠ 0) ∧
    (∀ i : ℕ, (hi : i + 1 < n - 1) → z ⟨i, by omega⟩ ≠ 0 ∨ z ⟨i + 1, hi⟩ ≠ 0)) := by rfl

/-- Characterization of `HasNoIsolatedZero`. -/
theorem hasNoIsolatedZero_iff {n : ℕ} (z : Fin (n - 1) → ℝ) :
    HasNoIsolatedZero z ↔ (∀ h : 0 < n - 1, z ⟨0, h⟩ ≠ 0) ∧
    (∀ h : 0 < n - 1, z ⟨n - 2, by omega⟩ ≠ 0) ∧
    (∀ i : ℕ, (hi : i + 1 < n - 1) → z ⟨i, by omega⟩ ≠ 0 ∨ z ⟨i + 1, hi⟩ ≠ 0) := Iff.rfl

/-- A nonnegative vector `z : Fin (n - 1) → ℝ` is viable if it has no isolated/endpoint zeros
and each maximal nonzero block `T_k(z)` maps `y_k` to `x_k` and `T_k(z)ᵀ` maps `x_k` to `y_k`. -/
def IsViable {n : ℕ} (d z : Fin (n - 1) → ℝ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ HasNoIsolatedZero z ∧ ∀ a b (hab : a ≤ b) (hbn : b < n - 1), IsNonzeroRun z a b →
      blockTMatrix d z a b hab hbn *ᵥ pathUnitY (b - a + 2) (blockWeights d a b hab hbn) =
        pathUnitX (b - a + 2) (blockWeights d a b hab hbn) ∧
      (blockTMatrix d z a b hab hbn)ᵀ *ᵥ pathUnitX (b - a + 2) (blockWeights d a b hab hbn) =
        pathUnitY (b - a + 2) (blockWeights d a b hab hbn)

/-- Definitional expansion of `IsViable`. -/
theorem isViable_def {n : ℕ} (d z : Fin (n - 1) → ℝ) :
    IsViable d z = ((∀ i, 0 ≤ z i) ∧ HasNoIsolatedZero z ∧
    ∀ a b (hab : a ≤ b) (hbn : b < n - 1), IsNonzeroRun z a b →
    blockTMatrix d z a b hab hbn *ᵥ pathUnitY (b - a + 2) (blockWeights d a b hab hbn) =
    pathUnitX (b - a + 2) (blockWeights d a b hab hbn) ∧
    (blockTMatrix d z a b hab hbn)ᵀ *ᵥ pathUnitX (b - a + 2) (blockWeights d a b hab hbn) =
    pathUnitY (b - a + 2) (blockWeights d a b hab hbn)) := by rfl

/-- Characterization of `IsViable`. -/
theorem isViable_iff {n : ℕ} (d z : Fin (n - 1) → ℝ) :
    IsViable d z ↔ (∀ i, 0 ≤ z i) ∧ HasNoIsolatedZero z ∧
    ∀ a b (hab : a ≤ b) (hbn : b < n - 1), IsNonzeroRun z a b →
    blockTMatrix d z a b hab hbn *ᵥ pathUnitY (b - a + 2) (blockWeights d a b hab hbn) =
    pathUnitX (b - a + 2) (blockWeights d a b hab hbn) ∧
    (blockTMatrix d z a b hab hbn)ᵀ *ᵥ pathUnitX (b - a + 2) (blockWeights d a b hab hbn) =
    pathUnitY (b - a + 2) (blockWeights d a b hab hbn) := Iff.rfl

/-- For any viable vector `z` and positive edge weights `d`, `∑ i, z i = viableBlockSum d z`. -/
theorem sum_eq_viableBlockSum_of_isViable {n : ℕ} {d z : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) (hz : IsViable d z) : ∑ i : Fin (n - 1), z i = viableBlockSum d z := by
  rw [sum_eq_sum_nonzeroBlocks z, viableBlockSum_def]
  congr 1; refine List.map_congr_left fun p hp ↦ ?_
  have hr := (mem_nonzeroBlocks_iff z p.1 p.2).mp hp
  have hp1 : p.1 ≤ p.2 := hr.1; have hp2 : p.2 < n - 1 := hr.2.1
  simp only [hp1, hp2, and_self, ↓reduceDIte]
  rw [sum_ite_interval_eq_fin (m := n - 1) (a := p.1) (b := p.2) (len := p.2 - p.1 + 1)
    (by omega) hp2 z, blockValue_def]
  have hpair := pathUnitX_dotProduct_pathTMatrix_mulVec_pathUnitY (n := p.2 - p.1 + 2) (by omega)
    (d := blockWeights d p.1 p.2 hp1 hp2) (fun _ ↦ by rw [blockWeights_apply]; exact (hd _).ne')
    (blockSubvec z p.1 p.2 hp1 hp2)
  rw [← blockTMatrix_def, (hz.2.2 p.1 p.2 hp1 hp2 hr).1, pathUnitX_dotProduct_self (by omega),
    show blockWeights d p.1 p.2 hp1 hp2 ⟨0, by omega⟩ = d ⟨p.1, by omega⟩ by simp] at hpair
  simp only [blockSubvec_apply] at hpair
  have h1 := (eq_div_iff (mul_pos (pathMu_norm_pos (by omega) _)
    (pathNu_norm_pos (by omega) _)).ne').mp hpair
  rw [one_mul, mul_comm (d ⟨p.1, by omega⟩)] at h1
  exact (eq_div_iff (hd ⟨p.1, by omega⟩).ne').mpr h1.symm

/-- Explicit viable witness for even `n`: `(1/d_0, 0, 1/d_2, 0, ..., 1/d_{n-2})`. -/
noncomputable def evenViableWitness {n : ℕ} (d : Fin (n - 1) → ℝ) : Fin (n - 1) → ℝ :=
  fun i ↦ if i.1 % 2 = 0 then (d i)⁻¹ else 0

/-- Definitional expansion of `evenViableWitness`. -/
theorem evenViableWitness_def {n : ℕ} (d : Fin (n - 1) → ℝ) :
    evenViableWitness d = fun i ↦ if i.1 % 2 = 0 then (d i)⁻¹ else 0 := by rfl

/-- Explicit viable witness for odd `n ≥ 3`:
`(d_1 / (d_0 √(d_0² + d_1²)), d_0 / (d_1 √(d_0² + d_1²)), 0, 1/d_3, 0, ..., 1/d_{n-2})`. -/
noncomputable def oddViableWitness {n : ℕ} (d : Fin (n - 1) → ℝ) : Fin (n - 1) → ℝ :=
  fun i ↦ if h1 : 1 < n - 1 then
      if i.1 = 0 then
        d ⟨1, h1⟩ / (d ⟨0, by omega⟩ * Real.sqrt (d ⟨0, by omega⟩ ^ 2 + d ⟨1, h1⟩ ^ 2))
      else if i.1 = 1 then
        d ⟨0, by omega⟩ / (d ⟨1, h1⟩ * Real.sqrt (d ⟨0, by omega⟩ ^ 2 + d ⟨1, h1⟩ ^ 2))
      else if i.1 % 2 = 1 then (d i)⁻¹ else 0
    else 0

/-- Definitional expansion of `oddViableWitness`. -/
theorem oddViableWitness_def {n : ℕ} (d : Fin (n - 1) → ℝ) :
    oddViableWitness d = fun i ↦ if h1 : 1 < n - 1 then if i.1 = 0 then
    d ⟨1, h1⟩ / (d ⟨0, by omega⟩ * Real.sqrt (d ⟨0, by omega⟩ ^ 2 + d ⟨1, h1⟩ ^ 2))
    else if i.1 = 1 then
    d ⟨0, by omega⟩ / (d ⟨1, h1⟩ * Real.sqrt (d ⟨0, by omega⟩ ^ 2 + d ⟨1, h1⟩ ^ 2))
    else if i.1 % 2 = 1 then (d i)⁻¹ else 0 else 0 := by rfl

private lemma pathTMatrix_two_viable {f u : Fin 1 → ℝ} (hf0 : 0 < f 0) (hu0 : u 0 = (f 0)⁻¹) :
    pathTMatrix 2 f u *ᵥ pathUnitY 2 f = pathUnitX 2 f ∧
    (pathTMatrix 2 f u)ᵀ *ᵥ pathUnitX 2 f = pathUnitY 2 f := by
  have hM : ‖WithLp.toLp 2 (pathMu 2 f)‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    change pathMu 2 f ⟨0, by omega⟩ ^ 2 = 1 ^ 2; rw [pathMu_zero (n := 2) (by omega)]
  have hN : ‖WithLp.toLp 2 (pathNu 2 f)‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    change pathNu 2 f ⟨0, by omega⟩ ^ 2 = 1 ^ 2; rw [pathNu_zero (n := 2) (by omega)]
  have hT00 : pathTMatrix 2 f u 0 0 = 1 := by
    have h := pathTMatrix_apply_diag (n := 2) f u 0
    change pathTMatrix 2 f u 0 0 = f 0 * u 0 at h; rw [h, hu0, mul_inv_cancel₀ hf0.ne']
  have hx0 : pathUnitX 2 f 0 = 1 := by
    rw [pathUnitX_apply, show pathMu 2 f 0 = 1 from pathMu_zero (n := 2) (by omega) f, hM, div_one]
  have hy0 : pathUnitY 2 f 0 = 1 := by
    rw [pathUnitY_apply, show pathNu 2 f 0 = 1 from pathNu_zero (n := 2) (by omega) f, hN, div_one]
  refine ⟨?_, ?_⟩
  · ext r; fin_cases r; dsimp; change ∑ c : Fin 1, pathTMatrix 2 f u 0 c * pathUnitY 2 f c = _
    rw [Fin.sum_univ_one, hT00, hy0, hx0, mul_one]
  · ext c; fin_cases c; dsimp; change ∑ r : Fin 1, pathTMatrix 2 f u r 0 * pathUnitX 2 f r = _
    rw [Fin.sum_univ_one, hT00, hx0, hy0, mul_one]

private lemma block_eq_singleton_viable {n : ℕ} {d z : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i)
    {a : ℕ} (ha : a < n - 1) (hza : z ⟨a, ha⟩ = (d ⟨a, ha⟩)⁻¹) :
    blockTMatrix d z a a le_rfl ha *ᵥ pathUnitY (a - a + 2) (blockWeights d a a le_rfl ha) =
    pathUnitX (a - a + 2) (blockWeights d a a le_rfl ha) ∧
    (blockTMatrix d z a a le_rfl ha)ᵀ *ᵥ pathUnitX (a - a + 2) (blockWeights d a a le_rfl ha) =
    pathUnitY (a - a + 2) (blockWeights d a a le_rfl ha) := by
  have aux : ∀ (k : ℕ) (_ : k = 0) (f u : Fin (k + 1) → ℝ),
      0 < f ⟨0, by omega⟩ → u ⟨0, by omega⟩ = (f ⟨0, by omega⟩)⁻¹ →
      pathTMatrix (k + 2) f u *ᵥ pathUnitY (k + 2) f = pathUnitX (k + 2) f ∧
        (pathTMatrix (k + 2) f u)ᵀ *ᵥ pathUnitX (k + 2) f = pathUnitY (k + 2) f := by
    rintro k rfl f u hf hu; exact pathTMatrix_two_viable hf hu
  rw [blockTMatrix_def]
  exact aux (a - a) (Nat.sub_self a) _ _ (by rw [blockWeights_apply]; exact hd _)
    (by simp only [blockSubvec_apply, blockWeights_apply, add_zero]; exact hza)

private lemma pathTMatrix_three_viable {f u : Fin 2 → ℝ} (hf0 : 0 < f 0) (hf1 : 0 < f 1)
    (hu0 : u 0 = f 1 / (f 0 * Real.sqrt (f 0 ^ 2 + f 1 ^ 2)))
    (hu1 : u 1 = f 0 / (f 1 * Real.sqrt (f 0 ^ 2 + f 1 ^ 2))) :
    pathTMatrix 3 f u *ᵥ pathUnitY 3 f = pathUnitX 3 f ∧
    (pathTMatrix 3 f u)ᵀ *ᵥ pathUnitX 3 f = pathUnitY 3 f := by
  set R : ℝ := Real.sqrt (f 0 ^ 2 + f 1 ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = f 0 ^ 2 + f 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hmu0 : pathMu 3 f 0 = 1 := pathMu_zero (n := 3) (by omega) f
  have hmu1 : pathMu 3 f 1 = f 0 / f 1 := by
    have h := pathMu_succ (n := 3) f (k := 0) (by omega)
    change pathMu 3 f 1 = pathMu 3 f 0 * (f 0 / f 1) at h; rw [h, hmu0, one_mul]
  have hM : ‖WithLp.toLp 2 (pathMu 3 f)‖ = R / f 1 :=
    (sq_eq_sq₀ (norm_nonneg _) (div_pos hR_pos hf1).le).mp <| by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change pathMu 3 f 0 ^ 2 + pathMu 3 f 1 ^ 2 = (R / f 1) ^ 2
      rw [hmu0, hmu1, div_pow, div_pow, hR_sq]; field_simp [hf1.ne']; ring
  have hN : ‖WithLp.toLp 2 (pathNu 3 f)‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    change pathNu 3 f ⟨0, by omega⟩ ^ 2 = 1 ^ 2; rw [pathNu_zero (n := 3) (by omega)]
  have hT0 : pathTMatrix 3 f u 0 0 = f 1 / R := by
    have h := pathTMatrix_apply_diag (n := 3) f u 0
    change pathTMatrix 3 f u 0 0 = f 0 * u 0 at h; rw [h, hu0]; field_simp [hf0.ne', hR_pos.ne']
  have hT1 : pathTMatrix 3 f u 1 0 = f 0 / R := by
    have h := pathTMatrix_apply_subdiag (n := 3) f u 0 (by omega)
    change pathTMatrix 3 f u 1 0 = f 1 * u 1 at h; rw [h, hu1]; field_simp [hf1.ne', hR_pos.ne']
  have hx0 : pathUnitX 3 f 0 = f 1 / R := by
    rw [pathUnitX_apply, hmu0, hM]; field_simp [hf1.ne', hR_pos.ne']
  have hx1 : pathUnitX 3 f 1 = f 0 / R := by
    rw [pathUnitX_apply, hmu1, hM]; field_simp [hf1.ne', hR_pos.ne']
  have hy0 : pathUnitY 3 f 0 = 1 := by
    rw [pathUnitY_apply, show pathNu 3 f 0 = 1 from pathNu_zero (n := 3) (by omega) f, hN, div_one]
  refine ⟨?_, ?_⟩
  · ext r; fin_cases r <;> dsimp
    · change ∑ c : Fin 1, pathTMatrix 3 f u 0 c * pathUnitY 3 f c = _
      rw [Fin.sum_univ_one, hT0, hy0, hx0, mul_one]
    · change ∑ c : Fin 1, pathTMatrix 3 f u 1 c * pathUnitY 3 f c = _
      rw [Fin.sum_univ_one, hT1, hy0, hx1, mul_one]
  · ext c; fin_cases c; dsimp
    change ∑ r : Fin 2, pathTMatrix 3 f u r 0 * pathUnitX 3 f r = pathUnitY 3 f 0
    rw [Fin.sum_univ_two, hT0, hT1, hx0, hx1, hy0]; field_simp [hR_pos.ne']; linarith [hR_sq]

/-- For even `n` and positive edge weights `d`, `evenViableWitness d` is viable. -/
theorem isViable_evenWitness {n : ℕ} (heven : Even n) {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) :
    IsViable d (evenViableWitness d) := by
  obtain ⟨m, rfl⟩ := heven
  refine ⟨fun i ↦ ?_, ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun i _ ↦ ?_⟩, fun a b hab hbn hr ↦ ?_⟩
  · rw [evenViableWitness_def]; dsimp only
    split_ifs <;> [exact inv_nonneg.mpr (hd i).le; exact le_rfl]
  · rw [evenViableWitness_def]; simp [inv_ne_zero (hd _).ne']
  · rw [evenViableWitness_def]; simp [show (m + m - 2) % 2 = 0 by omega, inv_ne_zero (hd _).ne']
  · rw [evenViableWitness_def]; dsimp only; rcases Nat.mod_two_eq_zero_or_one i with h | h
    · exact Or.inl (by simp [h, inv_ne_zero (hd _).ne'])
    · exact Or.inr (by simp [show (i + 1) % 2 = 0 by omega, inv_ne_zero (hd _).ne'])
  · have ha_even : a % 2 = 0 := by
      have hnz := hr.2.2.1 ⟨a, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      rw [evenViableWitness_def] at hnz; dsimp only at hnz
      by_contra hne; exact hnz (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
    obtain rfl : a = b := by
      by_contra hne; have hnz := hr.2.2.1 ⟨a + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      rw [evenViableWitness_def] at hnz; dsimp only at hnz
      exact hnz (ite_eq_right_iff.mpr fun h ↦ by omega)
    exact block_eq_singleton_viable hd hbn (by rw [evenViableWitness_def]; simp [ha_even])

/-- For odd `n ≥ 3` and positive edge weights `d`, `oddViableWitness d` is viable. -/
theorem isViable_oddWitness {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {d : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) : IsViable d (oddViableWitness d) := by
  obtain ⟨m, rfl⟩ := hodd; have h1lt : 1 < 2 * m + 1 - 1 := by omega
  have hd0 : 0 < d ⟨0, by omega⟩ := hd _; have hd1 : 0 < d ⟨1, h1lt⟩ := hd _
  have hR_pos : 0 < Real.sqrt (d ⟨0, by omega⟩ ^ 2 + d ⟨1, h1lt⟩ ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hz0_ne : oddViableWitness d ⟨0, by omega⟩ ≠ 0 := by
    rw [oddViableWitness_def]; simp only [h1lt, ↓reduceDIte, ↓reduceIte]
    exact (div_pos hd1 (mul_pos hd0 hR_pos)).ne'
  have hz1_ne : oddViableWitness d ⟨1, h1lt⟩ ≠ 0 := by
    rw [oddViableWitness_def]; dsimp only
    simp only [h1lt, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
    exact (div_pos hd0 (mul_pos hd1 hR_pos)).ne'
  have hz_ge2 : ∀ i : Fin (2 * m + 1 - 1), 2 ≤ i.1 →
      oddViableWitness d i = if i.1 % 2 = 1 then (d i)⁻¹ else 0 := fun i hi ↦ by
    rw [oddViableWitness_def]; dsimp only
    simp only [h1lt, ↓reduceDIte, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, ↓reduceIte]
  refine ⟨fun i ↦ ?_, ⟨fun _ ↦ hz0_ne, fun _ ↦ ?_, fun i hi ↦ ?_⟩, fun a b hab hbn hr ↦ ?_⟩
  · rw [oddViableWitness_def]; dsimp only; simp only [h1lt, ↓reduceDIte]
    split_ifs <;> [exact (div_pos hd1 (mul_pos hd0 hR_pos)).le;
      exact (div_pos hd0 (mul_pos hd1 hR_pos)).le; exact inv_nonneg.mpr (hd i).le; exact le_rfl]
  · by_cases hm : 2 * m + 1 - 2 = 1
    · convert hz1_ne using 2; exact Fin.ext (by dsimp; omega)
    · rw [hz_ge2 ⟨2 * m + 1 - 2, by omega⟩ (by dsimp; omega)]
      simp [show (2 * m - 1) % 2 = 1 by omega, inv_ne_zero (hd _).ne']
  · by_cases hi0 : i = 0
    · exact Or.inl (by convert hz0_ne using 2; exact Fin.ext (by dsimp; omega))
    · by_cases hi1 : i = 1
      · exact Or.inl (by convert hz1_ne using 2; exact Fin.ext (by dsimp; omega))
      · rcases Nat.mod_two_eq_zero_or_one i with h | h
        · right; rw [hz_ge2 ⟨i + 1, hi⟩ (by dsimp; omega)]
          simp [show (i + 1) % 2 = 1 by omega, inv_ne_zero (hd _).ne']
        · left; rw [hz_ge2 ⟨i, by omega⟩ (by dsimp; omega)]; simp [h, inv_ne_zero (hd _).ne']
  · by_cases ha0 : a = 0
    · subst ha0; obtain rfl : b = 1 := by
        have hge : 1 ≤ b := by
          by_contra hlt; have hb0 : b = 0 := by omega
          rw [hb0] at hr; exact hz1_ne (hr.2.2.2.2 h1lt)
        have hle : b ≤ 1 := by
          by_contra hgt; have h2lt : 2 < 2 * m + 1 - 1 := by omega
          exact hr.2.2.1 ⟨2, h2lt⟩ (by dsimp; omega) (by dsimp; omega)
            (by rw [hz_ge2 ⟨2, h2lt⟩ (by dsimp; omega)]; simp)
        omega
      rw [blockTMatrix_def]; exact pathTMatrix_three_viable (by rw [blockWeights_apply]; exact hd _)
        (by rw [blockWeights_apply]; exact hd _)
        (by simp only [blockSubvec_apply, blockWeights_apply, zero_add, oddViableWitness_def,
              h1lt, ↓reduceDIte]; rfl)
        (by simp only [blockSubvec_apply, blockWeights_apply, zero_add, oddViableWitness_def,
              h1lt, ↓reduceDIte]; rfl)
    · have ha_ge3 : 3 ≤ a := by
        by_contra hlt; rcases show a = 1 ∨ a = 2 by omega with rfl | rfl
        · exact hz0_ne (hr.2.2.2.1 (by omega) (by omega))
        · exact hr.2.2.1 ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            (by rw [hz_ge2 ⟨2, by omega⟩ (by dsimp; omega)]; simp)
      have ha_odd : a % 2 = 1 := by
        have hnz := hr.2.2.1 ⟨a, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rw [hz_ge2 ⟨a, by omega⟩ (by dsimp; omega)] at hnz
        by_contra hne; exact hnz (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
      obtain rfl : a = b := by
        by_contra hne; have hnz := hr.2.2.1 ⟨a + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rw [hz_ge2 ⟨a + 1, by omega⟩ (by dsimp; omega)] at hnz
        exact hnz (ite_eq_right_iff.mpr fun h ↦ by dsimp at h; omega)
      exact block_eq_singleton_viable hd hbn
        (by rw [hz_ge2 ⟨a, hbn⟩ (by dsimp; omega)]; simp [ha_odd])

/-- For every `n ≥ 2` and positive edge weights `d`, a viable vector `z` exists. -/
theorem exists_isViable {n : ℕ} (hn : 2 ≤ n) {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) :
    ∃ z : Fin (n - 1) → ℝ, IsViable d z := by
  rcases Nat.even_or_odd n with hev | hodd
  · exact ⟨evenViableWitness d, isViable_evenWitness hev hd⟩
  · exact ⟨oddViableWitness d, isViable_oddWitness (by obtain ⟨m, rfl⟩ := hodd; omega) hodd hd⟩

end Viability

/-! ### 4. Refinement Monotonicity (`prop_refine`) -/

section Refinement

private noncomputable def blockValue' {n : ℕ} (d : Fin (n - 1) → ℝ) (p : ℕ × ℕ) : ℝ :=
  if h : p.1 ≤ p.2 ∧ p.2 < n - 1 then blockValue d p.1 p.2 h.1 h.2 else 0

private lemma blockValue_eq_slice {n m : ℕ} {d : Fin (n - 1) → ℝ} {a b : ℕ}
    (hab : a ≤ b) (hbn : b < n - 1) (hm : b - a + 2 = m) {f : Fin (m - 1) → ℝ}
    (hf : ∀ (i : ℕ) (h1 : i < b - a + 1) (h2 : i < m - 1), d ⟨a + i, by omega⟩ = f ⟨i, h2⟩)
    (h0 : 0 < m - 1) : blockValue d a b hab hbn =
    ‖WithLp.toLp 2 (pathMu m f)‖ * ‖WithLp.toLp 2 (pathNu m f)‖ / f ⟨0, h0⟩ := by
  subst hm; have hfeq : blockWeights d a b hab hbn = f :=
    funext fun i ↦ by rw [blockWeights_apply]; exact hf i.1 i.2 i.2
  rw [blockValue_def, ← hfeq, blockWeights_apply]; simp

private lemma sum_map_filter_disjoint {α : Type*} (L : List α) (g : α → ℝ) (P P₁ P₂ : α → Bool)
    (hiff : ∀ x ∈ L, P x = true ↔ P₁ x = true ∨ P₂ x = true)
    (hdisj : ∀ x ∈ L, ¬ (P₁ x = true ∧ P₂ x = true)) :
    ((L.filter P).map g).sum = ((L.filter P₁).map g).sum + ((L.filter P₂).map g).sum := by
  induction L with
  | nil => simp
  | cons x tl ih =>
    have iht := ih (fun y hy ↦ hiff y (List.mem_cons_of_mem x hy))
      (fun y hy ↦ hdisj y (List.mem_cons_of_mem x hy))
    have hx := hiff x List.mem_cons_self; have hd := hdisj x List.mem_cons_self
    cases h1 : P₁ x <;> cases h2 : P₂ x <;> cases h0 : P x <;>
      simp_all only [List.filter_cons, ↓reduceIte, Bool.false_eq_true, List.map_cons,
        List.sum_cons, or_self, or_true, true_or, and_self, not_true_eq_false,
        iff_false, iff_true, not_false_eq_true] <;> linarith

private lemma list_eq_singleton_of_nodup {α : Type*} {L : List α} {x : α}
    (hnd : L.Nodup) (hmem : x ∈ L) (hall : ∀ y ∈ L, y = x) : L = [x] := by
  cases L with
  | nil => cases hmem
  | cons y tl =>
    obtain rfl : y = x := hall y List.mem_cons_self; cases tl with
    | nil => rfl
    | cons w ws =>
      have hwx : w = y := hall w (List.mem_cons_of_mem y List.mem_cons_self)
      exact absurd List.mem_cons_self (List.nodup_cons.mp (hwx ▸ hnd)).1

private lemma filter_nonzeroBlocks_eq_singleton {n : ℕ} {z' : Fin (n - 1) → ℝ} {a b : ℕ}
    (hrun : IsNonzeroRun z' a b) :
    (nonzeroBlocks z').filter (fun q ↦ decide (a ≤ q.1 ∧ q.2 ≤ b)) = [(a, b)] := by
  refine list_eq_singleton_of_nodup ((nodup_nonzeroBlocks z').filter _)
    (List.mem_filter.mpr ⟨(mem_nonzeroBlocks_iff z' a b).mpr hrun, by simp⟩) fun q hq ↦ ?_
  obtain ⟨hqm, hqp⟩ := List.mem_filter.mp hq; have hqr := (mem_nonzeroBlocks_iff z' q.1 q.2).mp hqm
  have := hrun.1; have := hqr.1; simp only [decide_eq_true_eq] at hqp
  rcases isNonzeroRun_trichotomy hrun hqr with ⟨h1, h2⟩ | _ | _
  · exact Prod.ext h1.symm h2.symm
  · omega
  · omega

private lemma sum_blockValue_subpartition_le {n : ℕ} {d z' : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) :
    ∀ m a b (hab : a ≤ b) (hbn : b < n - 1), b - a ≤ m → z' ⟨a, by omega⟩ ≠ 0 → z' ⟨b, hbn⟩ ≠ 0 →
    (∀ i, a ≤ i → (hi : i + 1 ≤ b) → z' ⟨i, by omega⟩ ≠ 0 ∨ z' ⟨i + 1, by omega⟩ ≠ 0) →
    (0 < a → ∀ ha : a - 1 < n - 1, z' ⟨a - 1, ha⟩ = 0) → (∀ h : b + 1 < n - 1, z' ⟨b + 1, h⟩ = 0) →
    (((nonzeroBlocks z').filter fun q ↦ decide (a ≤ q.1 ∧ q.2 ≤ b)).map (blockValue' d)).sum ≤
    blockValue d a b hab hbn := by
  intro m; induction m with
  | zero =>
    intro a b hab hbn hba ha_nz _ _ hleft hright
    obtain rfl : a = b := by omega
    have hrun : IsNonzeroRun z' a a := ⟨le_rfl, hbn, fun i h1 h2 ↦
      (show i = ⟨a, hbn⟩ from Fin.ext (by dsimp; omega)) ▸ ha_nz, hleft, hright⟩
    rw [filter_nonzeroBlocks_eq_singleton hrun, List.map_singleton, List.sum_singleton, blockValue']
    simp only [le_rfl, hbn, and_self, ↓reduceDIte]
  | succ m ih =>
    intro a b hab hbn hba ha_nz hb_nz hno hleft hright
    by_cases hall : ∀ i : Fin (n - 1), a ≤ i.1 → i.1 ≤ b → z' i ≠ 0
    · rw [filter_nonzeroBlocks_eq_singleton ⟨hab, hbn, hall, hleft, hright⟩, List.map_singleton,
        List.sum_singleton, blockValue']
      simp only [hab, hbn, and_self, ↓reduceDIte, le_rfl]
    · push Not at hall; obtain ⟨p, hap, hpb, hzp⟩ := hall
      have ha_lt : a < p.1 := lt_of_le_of_ne hap fun h ↦
        ha_nz ((show (⟨a, by omega⟩ : Fin (n - 1)) = p from Fin.ext h) ▸ hzp)
      have hp_lt : p.1 < b := lt_of_le_of_ne hpb fun h ↦
        hb_nz ((show (⟨b, hbn⟩ : Fin (n - 1)) = p from Fin.ext h.symm) ▸ hzp)
      have hp_eq : (⟨p.1 - 1 + 1, by omega⟩ : Fin (n - 1)) = p :=
        Fin.ext (show p.1 - 1 + 1 = p.1 by omega)
      have hpm1_nz : z' ⟨p.1 - 1, by omega⟩ ≠ 0 :=
        (hno (p.1 - 1) (by omega) (by omega)).resolve_right fun h ↦ h (congrArg z' hp_eq ▸ hzp)
      have hpp1_nz : z' ⟨p.1 + 1, by omega⟩ ≠ 0 :=
        (hno p.1 (by omega) (by omega)).resolve_left fun h ↦ h (congrArg z' (Fin.ext rfl) ▸ hzp)
      have hsplit := sum_map_filter_disjoint (nonzeroBlocks z') (blockValue' d)
        (fun q ↦ decide (a ≤ q.1 ∧ q.2 ≤ b)) (fun q ↦ decide (a ≤ q.1 ∧ q.2 ≤ p.1 - 1))
        (fun q ↦ decide (p.1 + 1 ≤ q.1 ∧ q.2 ≤ b))
        (fun q hq ↦ by
          have hqr := (mem_nonzeroBlocks_iff z' q.1 q.2).mp hq
          have := hqr.1; simp only [decide_eq_true_eq]
          refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩
          by_cases hqp : q.2 < p.1
          · exact Or.inl ⟨h1, by omega⟩
          · by_cases hqp' : p.1 < q.1
            · exact Or.inr ⟨by omega, h2⟩
            · exact absurd hzp (hqr.2.2.1 p (by omega) (by omega)))
        (fun q hq ↦ by
          have := ((mem_nonzeroBlocks_iff z' q.1 q.2).mp hq).1
          simp only [decide_eq_true_eq]; omega)
      have hL := ih a (p.1 - 1) (by omega) (by omega) (by omega) ha_nz hpm1_nz
        (fun i hi1 hi2 ↦ hno i hi1 (by omega)) hleft (fun _ ↦ congrArg z' hp_eq ▸ hzp)
      have hR := ih (p.1 + 1) b (by omega) hbn (by omega) hpp1_nz hb_nz
        (fun i hi1 hi2 ↦ hno i (by omega) hi2) (fun _ _ ↦ congrArg z' (Fin.ext rfl) ▸ hzp) hright
      have hcut := sum_norm_pathMu_mul_norm_pathNu_div_slice_le (n := b - a + 2) (p := p.1 - a)
        (by omega) (by omega) (d := blockWeights d a b hab hbn)
        (fun _ ↦ by rw [blockWeights_apply]; exact hd _)
      have hf1 := blockValue_eq_slice (d := d) (a := a) (b := p.1 - 1) (by omega) (by omega)
        (show p.1 - 1 - a + 2 = p.1 - a + 1 by omega)
        (f := sliceEdgeWeights (n := b - a + 2) (blockWeights d a b hab hbn) 0 (p.1 - a) (by omega))
        (fun i _ _ ↦ by simp only [sliceEdgeWeights_apply, blockWeights_apply]
                        exact congrArg d (Fin.ext (by dsimp; omega))) (by omega)
      have hf2 := blockValue_eq_slice (d := d) (a := p.1 + 1) (b := b) (by omega) hbn
        (show b - (p.1 + 1) + 2 = b - a + 2 - 2 - (p.1 - a) + 1 by omega)
        (f := sliceEdgeWeights (n := b - a + 2) (blockWeights d a b hab hbn)
          (p.1 - a + 1) (b - a + 2 - 2 - (p.1 - a)) (by omega))
        (fun i _ _ ↦ by simp only [sliceEdgeWeights_apply, blockWeights_apply]
                        exact congrArg d (Fin.ext (by dsimp; omega))) (by omega)
      have htop : blockValue d a b hab hbn =
          ‖WithLp.toLp 2 (pathMu (b - a + 2) (blockWeights d a b hab hbn))‖ *
            ‖WithLp.toLp 2 (pathNu (b - a + 2) (blockWeights d a b hab hbn))‖ /
            blockWeights d a b hab hbn ⟨0, by omega⟩ := by rw [blockValue_def]; simp
      dsimp only at hcut; linarith

/-- **Refinement monotonicity**: if `z` and `z'` are viable and
`z' i = 0` whenever `z i = 0`, then `∑ i, z' i ≤ ∑ i, z i`. -/
theorem prop_refine {n : ℕ} {d z z' : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i)
    (hz : IsViable d z) (hz' : IsViable d z') (href : ∀ i, z i = 0 → z' i = 0) :
    ∑ i : Fin (n - 1), z' i ≤ ∑ i : Fin (n - 1), z i := by
  rw [sum_eq_viableBlockSum_of_isViable hd hz', sum_eq_viableBlockSum_of_isViable hd hz,
    viableBlockSum_def, viableBlockSum_def]
  have hpart : ∀ (M : List (ℕ × ℕ)), M.Pairwise (fun p₁ p₂ ↦ p₁.2 + 1 < p₂.1) →
      (((nonzeroBlocks z').filter fun q ↦ decide (∃ p ∈ M, p.1 ≤ q.1 ∧ q.2 ≤ p.2)).map
          (blockValue' d)).sum = (M.map fun p ↦ (((nonzeroBlocks z').filter fun q ↦
          decide (p.1 ≤ q.1 ∧ q.2 ≤ p.2)).map (blockValue' d)).sum).sum := fun M hM ↦ by
    induction M with
    | nil => simp
    | cons p tl ih =>
      rw [List.pairwise_cons] at hM; rw [List.map_cons, List.sum_cons, ← ih hM.2]
      exact sum_map_filter_disjoint (nonzeroBlocks z') (blockValue' d) _ _ _
        (fun q _ ↦ by simp only [decide_eq_true_eq, List.mem_cons, exists_eq_or_imp])
        (fun q hq ↦ by
          have := ((mem_nonzeroBlocks_iff z' q.1 q.2).mp hq).1
          simp only [decide_eq_true_eq]; rintro ⟨⟨_, h2⟩, ⟨r, hr, h3, _⟩⟩; have := hM.1 r hr; omega)
  have hcover : (nonzeroBlocks z').filter
      (fun q ↦ decide (∃ p ∈ nonzeroBlocks z, p.1 ≤ q.1 ∧ q.2 ≤ p.2)) = nonzeroBlocks z' := by
    refine List.filter_eq_self.mpr fun q hq ↦ ?_; simp only [decide_eq_true_eq]
    have hqr := (mem_nonzeroBlocks_iff z' q.1 q.2).mp hq
    have hq1 : q.1 ≤ q.2 := hqr.1; have hq2 : q.2 < n - 1 := hqr.2.1
    obtain ⟨a, b, hrab, ha, hb⟩ := exists_isNonzeroRun_of_ne_zero fun h0 ↦
      hqr.2.2.1 ⟨q.1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (href _ h0)
    dsimp at ha hb; refine ⟨(a, b), (mem_nonzeroBlocks_iff z a b).mpr hrab, ha, ?_⟩
    by_contra hgt; have hb1 : b + 1 < n - 1 := by omega
    exact hqr.2.2.1 ⟨b + 1, hb1⟩ (by dsimp; omega) (by dsimp; omega) (href _ (hrab.2.2.2.2 hb1))
  have hbound : ∀ p ∈ nonzeroBlocks z,
      (((nonzeroBlocks z').filter fun q ↦ decide (p.1 ≤ q.1 ∧ q.2 ≤ p.2)).map (blockValue' d)).sum ≤
        blockValue' d p := by
    intro p hp; have hr := (mem_nonzeroBlocks_iff z p.1 p.2).mp hp
    have hp1 : p.1 ≤ p.2 := hr.1; have hp2 : p.2 < n - 1 := hr.2.1
    rw [blockValue']; simp only [hp1, hp2, and_self, ↓reduceDIte]
    have ha_nz : z' ⟨p.1, by omega⟩ ≠ 0 := by
      by_cases hp0 : p.1 = 0
      · convert hz'.2.1.1 (by omega) using 2; exact Fin.ext (by dsimp; omega)
      · rcases hz'.2.1.2.2 (p.1 - 1) (by omega) with h | h
        · exact absurd (href _ (hr.2.2.2.1 (by omega) (by omega))) h
        · convert h using 2; exact Fin.ext (by dsimp; omega)
    have hb_nz : z' ⟨p.2, hp2⟩ ≠ 0 := by
      by_cases hpe : p.2 + 1 < n - 1
      · exact (hz'.2.1.2.2 p.2 hpe).resolve_right (not_not.mpr (href _ (hr.2.2.2.2 hpe)))
      · convert hz'.2.1.2.1 (by omega) using 2; exact Fin.ext (by dsimp; omega)
    exact sum_blockValue_subpartition_le hd (p.2 - p.1) p.1 p.2 hp1 hp2 le_rfl ha_nz hb_nz
      (fun i _ hi2 ↦ hz'.2.1.2.2 i (by omega))
      (fun h ha ↦ href _ (hr.2.2.2.1 h ha)) (fun h ↦ href _ (hr.2.2.2.2 h))
  change ((nonzeroBlocks z').map (blockValue' d)).sum ≤ ((nonzeroBlocks z).map (blockValue' d)).sum
  rw [← hcover, hpart (nonzeroBlocks z) (pairwise_nonzeroBlocks z)]
  exact List.sum_le_sum fun p hp ↦ hbound p hp

end Refinement

end Papers.arxiv_2409_04146
