module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Hirsch, Federico Pichi, Jan S.
   Hesthaven, "Neural Empirical Interpolation Method for Nonlinear Model Reduction",
   arXiv:2406.03562, https://arxiv.org/abs/2406.03562, DOI: https://doi.org/10.1137/24m1681434.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03562.Defs
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Output Data Orthogonalization, Mode-Training Loss, and Weighting Kernels

This module formalizes the output-data Gram–Schmidt orthogonalization procedure, exact orthonormal
constant-mode sequence generation, weighted squared mode-training loss, and localized parameter
weighting kernels of NEIM from Sections 3.1–3.3 and 4.3 of Hirsch, Pichi, and Hesthaven
(`arXiv:2406.03562`).

## Main declarations

- `Papers.arxiv_2406_03562.neimGramSchmidtUnnorm`, `neimGramSchmidt`: sequential output-data
  orthogonalization and normalization (`alg:gram_schmidt`), with unit-norm, span-invariance, and
  orthogonality theorems (`norm_neimGramSchmidt`, `neimGramSchmidtUnnorm_sub_mem_span`,
  `inner_neimGramSchmidt_eq_zero`).
- `Papers.arxiv_2406_03562.neimExactModesPrefix`, `neimExactModes`: inductive constant-mode
  Gram–Schmidt sequence generated from training vectors `y₁, …, y_k ∈ ℝ^r`, proved orthonormal and
  span-preserving whenever `y` is linearly independent (`orthonormal_neimExactModes`,
  `span_neimExactModes_eq`, `span_neimExactModes_eq_top`).
- `Papers.arxiv_2406_03562.neimModeLoss`, `kroneckerWeight`, `gaussianWeight`,
  `radialCutoffWeight`: weighted neural-network mode-training loss and localized error/training
  weight kernels.

## Source correspondence

From `NEIM.tex` (`arXiv:2406.03562`):

- `\label{alg:gram_schmidt}` (`NEIM.tex:239-254`): `neimGramSchmidtUnnorm`, `neimGramSchmidt`,
  `neimExactModes`, `orthonormal_neimExactModes`, `span_neimExactModes_eq_top`.
- `\label{eq:network_first_mode}`, `\label{eq:network_j_mode}` (`NEIM.tex:189-193`, `257-261`):
  `neimModeLoss`, `neimModeLoss_eq_zero_iff`.
- `\label{sec:weights_and_stopping}` (`NEIM.tex:330-337`, `676-681`): `kroneckerWeight`,
  `gaussianWeight`, `radialCutoffWeight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_03562

open scoped InnerProductSpace

/-! ### Output Data Orthogonalization -/

section GramSchmidt

/-- Unnormalized sequential Gram–Schmidt sweep updating `z ← y` by
`z ← z - (⟪z, m_k⟫ / ‖m_k‖²) m_k` for `k = 0, …, j - 1`. -/
noncomputable def neimGramSchmidtUnnorm {r : ℕ} (y : EuclideanSpace ℝ (Fin r)) :
    {j : ℕ} → (Fin j → EuclideanSpace ℝ (Fin r)) → EuclideanSpace ℝ (Fin r)
  | 0, _ => y
  | j + 1, ms =>
    let z := neimGramSchmidtUnnorm y (Fin.init ms)
    let mLast := ms (Fin.last j)
    z - (⟪z, mLast⟫_ℝ / ‖mLast‖ ^ 2) • mLast

@[simp, grind =]
lemma neimGramSchmidtUnnorm_zero {r : ℕ} (y : EuclideanSpace ℝ (Fin r))
    (ms : Fin 0 → EuclideanSpace ℝ (Fin r)) :
    neimGramSchmidtUnnorm y ms = y := by rfl

lemma neimGramSchmidtUnnorm_succ {r j : ℕ} (y : EuclideanSpace ℝ (Fin r))
    (ms : Fin (j + 1) → EuclideanSpace ℝ (Fin r)) :
    neimGramSchmidtUnnorm y ms =
      neimGramSchmidtUnnorm y (Fin.init ms) -
        (⟪neimGramSchmidtUnnorm y (Fin.init ms), ms (Fin.last j)⟫_ℝ /
          ‖ms (Fin.last j)‖ ^ 2) • ms (Fin.last j) := by rfl

@[simp, grind =]
lemma neimGramSchmidtUnnorm_snoc {r j : ℕ} (y : EuclideanSpace ℝ (Fin r))
    (ms : Fin j → EuclideanSpace ℝ (Fin r)) (m : EuclideanSpace ℝ (Fin r)) :
    neimGramSchmidtUnnorm y (Fin.snoc ms m) =
      neimGramSchmidtUnnorm y ms -
        (⟪neimGramSchmidtUnnorm y ms, m⟫_ℝ / ‖m‖ ^ 2) • m := by
  simp [neimGramSchmidtUnnorm_succ]

/-- Normalized output-data Gram–Schmidt target `z / ‖z‖₂`. -/
noncomputable def neimGramSchmidt {r j : ℕ} (y : EuclideanSpace ℝ (Fin r))
    (ms : Fin j → EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin r) :=
  ‖neimGramSchmidtUnnorm y ms‖⁻¹ • neimGramSchmidtUnnorm y ms

lemma neimGramSchmidt_def {r j : ℕ} (y : EuclideanSpace ℝ (Fin r))
    (ms : Fin j → EuclideanSpace ℝ (Fin r)) :
    neimGramSchmidt y ms = ‖neimGramSchmidtUnnorm y ms‖⁻¹ • neimGramSchmidtUnnorm y ms := by rfl

/-- At `j = 0` (the NEIM initialization step), `neimGramSchmidt` simply normalizes `y` to
`y / ‖y‖₂`. -/
@[simp]
lemma neimGramSchmidt_zero {r : ℕ} (y : EuclideanSpace ℝ (Fin r))
    (ms : Fin 0 → EuclideanSpace ℝ (Fin r)) :
    neimGramSchmidt y ms = ‖y‖⁻¹ • y := by rfl

/-- Whenever the unnormalized sweep residual is nonzero, `neimGramSchmidt` produces a unit vector
(`‖z^{(j)}‖₂ = 1`). -/
theorem norm_neimGramSchmidt {r j : ℕ} {y : EuclideanSpace ℝ (Fin r)}
    {ms : Fin j → EuclideanSpace ℝ (Fin r)}
    (hz : neimGramSchmidtUnnorm y ms ≠ 0) :
    ‖neimGramSchmidt y ms‖ = 1 := by
  rw [neimGramSchmidt_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)

/-- The difference `neimGramSchmidtUnnorm y ms - y` lies in the span of the previously computed
vectors `ms`. -/
theorem neimGramSchmidtUnnorm_sub_mem_span {r : ℕ} (y : EuclideanSpace ℝ (Fin r)) :
    ∀ {j : ℕ} (ms : Fin j → EuclideanSpace ℝ (Fin r)),
      neimGramSchmidtUnnorm y ms - y ∈ Submodule.span ℝ (Set.range ms)
  | 0, _ => by simp
  | j + 1, ms => by
    rw [neimGramSchmidtUnnorm_succ]
    have hprev :
        neimGramSchmidtUnnorm y (Fin.init ms) - y ∈ Submodule.span ℝ (Set.range ms) := by
      refine Submodule.span_mono ?_ (neimGramSchmidtUnnorm_sub_mem_span y (Fin.init ms))
      rintro _ ⟨k, rfl⟩
      exact ⟨k.castSucc, rfl⟩
    have hlast :
        (⟪neimGramSchmidtUnnorm y (Fin.init ms), ms (Fin.last j)⟫_ℝ /
          ‖ms (Fin.last j)‖ ^ 2) • ms (Fin.last j) ∈ Submodule.span ℝ (Set.range ms) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last j, rfl⟩)
    have hsplit :
        neimGramSchmidtUnnorm y (Fin.init ms) -
            (⟪neimGramSchmidtUnnorm y (Fin.init ms), ms (Fin.last j)⟫_ℝ /
              ‖ms (Fin.last j)‖ ^ 2) • ms (Fin.last j) - y =
          (neimGramSchmidtUnnorm y (Fin.init ms) - y) -
            (⟪neimGramSchmidtUnnorm y (Fin.init ms), ms (Fin.last j)⟫_ℝ /
              ‖ms (Fin.last j)‖ ^ 2) • ms (Fin.last j) := by abel
    rw [hsplit]
    exact Submodule.sub_mem _ hprev hlast

/-- If `y` does not lie in the span of `ms`, then `neimGramSchmidtUnnorm y ms ≠ 0`, so the
normalized vector `neimGramSchmidt y ms` has Euclidean norm `1`. -/
theorem neimGramSchmidtUnnorm_ne_zero_of_notMem_span {r j : ℕ}
    {y : EuclideanSpace ℝ (Fin r)} {ms : Fin j → EuclideanSpace ℝ (Fin r)}
    (hy : y ∉ Submodule.span ℝ (Set.range ms)) :
    neimGramSchmidtUnnorm y ms ≠ 0 := by
  intro h0
  apply hy
  have hmem := neimGramSchmidtUnnorm_sub_mem_span y ms
  rw [h0, zero_sub] at hmem
  exact (Submodule.neg_mem_iff _).mp hmem

/-- When the reference vectors `ms` are nonzero and pairwise orthogonal, the unnormalized
Gram–Schmidt sweep produces a vector strictly orthogonal to every `ms k`. -/
theorem inner_neimGramSchmidtUnnorm_eq_zero {r : ℕ} (y : EuclideanSpace ℝ (Fin r)) :
    ∀ {j : ℕ} {ms : Fin j → EuclideanSpace ℝ (Fin r)},
      (∀ k : Fin j, ms k ≠ 0) →
      Pairwise (fun a b : Fin j ↦ ⟪ms a, ms b⟫_ℝ = 0) →
      ∀ k : Fin j, ⟪neimGramSchmidtUnnorm y ms, ms k⟫_ℝ = 0
  | 0, _, _, _, k => Fin.elim0 k
  | j + 1, ms, hnz, horth, k => by
    rw [neimGramSchmidtUnnorm_succ, inner_sub_left, inner_smul_left]
    simp only [conj_trivial]
    refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
    · have hnorm : ‖ms (Fin.last j)‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (hnz (Fin.last j)))
      rw [real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm, sub_self]
    · have hinit_nz : ∀ a : Fin j, Fin.init ms a ≠ 0 := fun a ↦ hnz a.castSucc
      have hinit_orth : Pairwise (fun a b : Fin j ↦ ⟪Fin.init ms a, Fin.init ms b⟫_ℝ = 0) :=
        fun a b hab ↦ horth ((Fin.castSucc_injective j).ne hab)
      have h1 := inner_neimGramSchmidtUnnorm_eq_zero y hinit_nz hinit_orth k₀
      have h2 : ⟪ms (Fin.last j), ms k₀.castSucc⟫_ℝ = 0 :=
        horth (Fin.castSucc_lt_last k₀).ne.symm
      simpa [Fin.init, h2] using h1

/-- When the reference vectors `ms` are nonzero and pairwise orthogonal, the normalized output
`neimGramSchmidt y ms` is orthogonal to every `ms k`. -/
theorem inner_neimGramSchmidt_eq_zero {r j : ℕ} (y : EuclideanSpace ℝ (Fin r))
    {ms : Fin j → EuclideanSpace ℝ (Fin r)}
    (hnz : ∀ k : Fin j, ms k ≠ 0)
    (horth : Pairwise (fun a b : Fin j ↦ ⟪ms a, ms b⟫_ℝ = 0))
    (k : Fin j) :
    ⟪neimGramSchmidt y ms, ms k⟫_ℝ = 0 := by
  rw [neimGramSchmidt_def, inner_smul_left,
    inner_neimGramSchmidtUnnorm_eq_zero y hnz horth k, mul_zero]

/-! ### Exact Constant-Mode Orthonormal Sequence (`NEIM.tex:239-241`, `390-392`, `428`) -/

/-- Recursive `j`-element prefix of exact constant Gram–Schmidt modes generated from training
vectors `y : Fin k → EuclideanSpace ℝ (Fin r)`. -/
noncomputable def neimExactModesPrefix {k r : ℕ}
    (y : Fin k → EuclideanSpace ℝ (Fin r)) :
    (j : ℕ) → j ≤ k → (Fin j → EuclideanSpace ℝ (Fin r))
  | 0, _ => Fin.elim0
  | j + 1, hj =>
    let prev := neimExactModesPrefix y j (Nat.le_of_succ_le hj)
    Fin.snoc prev (neimGramSchmidt (y ⟨j, hj⟩) prev)

@[simp]
lemma neimExactModesPrefix_zero {k r : ℕ} (y : Fin k → EuclideanSpace ℝ (Fin r)) (h0 : 0 ≤ k) :
    neimExactModesPrefix y 0 h0 = Fin.elim0 := by rfl

lemma neimExactModesPrefix_succ {k r : ℕ} (y : Fin k → EuclideanSpace ℝ (Fin r))
    (j : ℕ) (hj : j + 1 ≤ k) :
    neimExactModesPrefix y (j + 1) hj =
      Fin.snoc (neimExactModesPrefix y j (Nat.le_of_succ_le hj))
        (neimGramSchmidt (y ⟨j, hj⟩) (neimExactModesPrefix y j (Nat.le_of_succ_le hj))) := by rfl

/-- Exact constant Gram–Schmidt mode sequence `z^{(1)}, …, z^{(k)}` generated from `y₁, …, y_k`. -/
noncomputable def neimExactModes {k r : ℕ}
    (y : Fin k → EuclideanSpace ℝ (Fin r)) : Fin k → EuclideanSpace ℝ (Fin r) :=
  neimExactModesPrefix y k le_rfl

lemma neimExactModes_def {k r : ℕ} (y : Fin k → EuclideanSpace ℝ (Fin r)) :
    neimExactModes y = neimExactModesPrefix y k le_rfl := by rfl

private theorem orthonormal_and_span_neimExactModesPrefix {k r : ℕ}
    {y : Fin k → EuclideanSpace ℝ (Fin r)} (hli : LinearIndependent ℝ y) :
    ∀ (j : ℕ) (hj : j ≤ k),
      Orthonormal ℝ (neimExactModesPrefix y j hj) ∧
        Submodule.span ℝ (Set.range (neimExactModesPrefix y j hj)) =
          Submodule.span ℝ (Set.range fun a : Fin j ↦ y (Fin.castLE hj a))
  | 0, hj => by
    refine ⟨⟨fun a ↦ Fin.elim0 a, fun {a} ↦ Fin.elim0 a⟩, ?_⟩
    simp [Set.range_eq_empty]
  | j + 1, hj => by
    have hj' : j ≤ k := Nat.le_of_succ_le hj
    obtain ⟨horth_prev, hspan_prev⟩ := orthonormal_and_span_neimExactModesPrefix hli j hj'
    set prev := neimExactModesPrefix y j hj'
    have hy_notMem : y ⟨j, hj⟩ ∉ Submodule.span ℝ (Set.range prev) := by
      rw [hspan_prev]
      intro hmem
      have hli_sub : LinearIndependent ℝ (fun a : Fin (j + 1) ↦ y (Fin.castLE hj a)) :=
        hli.comp (Fin.castLE hj) (Fin.castLE_injective hj)
      have hnot := LinearIndependent.notMem_span_image hli_sub
        (s := ↑(Finset.univ.image (Fin.castSucc : Fin j → Fin (j + 1))))
        (x := Fin.last j) (by simp)
      apply hnot
      have hset : ((fun a : Fin (j + 1) ↦ y (Fin.castLE hj a)) ''
          ↑(Finset.image (Fin.castSucc : Fin j → Fin (j + 1)) Finset.univ)) =
          Set.range (fun a : Fin j ↦ y (Fin.castLE hj' a)) := by
        ext x
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image, Set.mem_range]
        constructor
        · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
        · rintro ⟨a, rfl⟩; exact ⟨a.castSucc, ⟨a, rfl⟩, rfl⟩
      rw [hset]
      exact hmem
    have hu_nz : neimGramSchmidtUnnorm (y ⟨j, hj⟩) prev ≠ 0 :=
      neimGramSchmidtUnnorm_ne_zero_of_notMem_span hy_notMem
    set zLast := neimGramSchmidt (y ⟨j, hj⟩) prev
    have hz_norm : ‖zLast‖ = 1 := norm_neimGramSchmidt hu_nz
    have hprev_nz : ∀ a : Fin j, prev a ≠ 0 := fun a ↦ by
      intro h0
      have h1 := horth_prev.1 a
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    have hz_orth : ∀ a : Fin j, ⟪zLast, prev a⟫_ℝ = 0 :=
      inner_neimGramSchmidt_eq_zero (y ⟨j, hj⟩) hprev_nz horth_prev.2
    rw [neimExactModesPrefix_succ]
    change Orthonormal ℝ (Fin.snoc prev zLast) ∧
      Submodule.span ℝ (Set.range (Fin.snoc prev zLast)) =
        Submodule.span ℝ (Set.range fun a : Fin (j + 1) ↦ y (Fin.castLE hj a))
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a
      refine Fin.lastCases ?_ (fun a₀ ↦ ?_) a
      · simpa using hz_norm
      · simpa using horth_prev.1 a₀
    · intro a b
      refine Fin.lastCases ?_ (fun a₀ ↦ ?_) a
      · refine Fin.lastCases (fun hab ↦ absurd rfl hab) (fun b₀ _ ↦ ?_) b
        simpa using hz_orth b₀
      · refine Fin.lastCases (fun _ ↦ ?_) (fun b₀ hab' ↦ ?_) b
        · dsimp only; rw [real_inner_comm]; simpa using hz_orth a₀
        · have hab₀ : a₀ ≠ b₀ := fun h ↦ hab' (congrArg Fin.castSucc h)
          simpa using horth_prev.2 hab₀
    · apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        refine Fin.lastCases ?_ (fun a₀ ↦ ?_) a
        · simp only [Fin.snoc_last]
          dsimp only [zLast]
          rw [neimGramSchmidt_def]
          refine Submodule.smul_mem _ _ ?_
          have hsub := neimGramSchmidtUnnorm_sub_mem_span (y ⟨j, hj⟩) prev
          rw [hspan_prev] at hsub
          have hprev_le :
              Submodule.span ℝ (Set.range fun b : Fin j ↦ y (Fin.castLE hj' b)) ≤
                Submodule.span ℝ (Set.range fun b : Fin (j + 1) ↦ y (Fin.castLE hj b)) := by
            refine Submodule.span_mono ?_
            rintro _ ⟨b, rfl⟩
            exact ⟨b.castSucc, rfl⟩
          have hy_last :
              y ⟨j, hj⟩ ∈
                Submodule.span ℝ (Set.range fun b : Fin (j + 1) ↦ y (Fin.castLE hj b)) :=
            Submodule.subset_span ⟨Fin.last j, rfl⟩
          have heq :
              neimGramSchmidtUnnorm (y ⟨j, hj⟩) prev =
                (neimGramSchmidtUnnorm (y ⟨j, hj⟩) prev - y ⟨j, hj⟩) + y ⟨j, hj⟩ := by abel
          rw [heq]
          exact Submodule.add_mem _ (hprev_le hsub) hy_last
        · simp only [Fin.snoc_castSucc]
          have hmem : prev a₀ ∈ Submodule.span ℝ (Set.range prev) :=
            Submodule.subset_span ⟨a₀, rfl⟩
          rw [hspan_prev] at hmem
          refine Submodule.span_mono ?_ hmem
          rintro _ ⟨b, rfl⟩
          exact ⟨b.castSucc, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        refine Fin.lastCases ?_ (fun a₀ ↦ ?_) a
        · dsimp only
          have hsub := neimGramSchmidtUnnorm_sub_mem_span (y ⟨j, hj⟩) prev
          have hprev_le :
              Submodule.span ℝ (Set.range prev) ≤
                Submodule.span ℝ (Set.range (Fin.snoc prev zLast)) := by
            refine Submodule.span_mono ?_
            rintro _ ⟨b, rfl⟩
            exact ⟨b.castSucc, by simp⟩
          have hu_eq : neimGramSchmidtUnnorm (y ⟨j, hj⟩) prev =
              ‖neimGramSchmidtUnnorm (y ⟨j, hj⟩) prev‖ • zLast := by
            dsimp only [zLast]
            rw [neimGramSchmidt_def, smul_smul,
              mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu_nz), one_smul]
          have hu_mem : neimGramSchmidtUnnorm (y ⟨j, hj⟩) prev ∈
              Submodule.span ℝ (Set.range (Fin.snoc prev zLast)) := by
            rw [hu_eq]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last j, by simp⟩)
          have hy_eq :
              y (Fin.castLE hj (Fin.last j)) =
                neimGramSchmidtUnnorm (y ⟨j, hj⟩) prev -
                  (neimGramSchmidtUnnorm (y ⟨j, hj⟩) prev - y ⟨j, hj⟩) := by
            change y ⟨j, hj⟩ = _; abel
          rw [hy_eq]
          exact Submodule.sub_mem _ hu_mem (hprev_le hsub)
        · dsimp only
          have hmem : y (Fin.castLE hj' a₀) ∈
              Submodule.span ℝ (Set.range fun b : Fin j ↦ y (Fin.castLE hj' b)) :=
            Submodule.subset_span ⟨a₀, rfl⟩
          rw [← hspan_prev] at hmem
          refine Submodule.span_mono ?_ hmem
          rintro _ ⟨b, rfl⟩
          exact ⟨b.castSucc, by simp⟩

/-- For any linearly independent family `y : Fin k → EuclideanSpace ℝ (Fin r)`, the exact
constant-mode Gram–Schmidt vectors `neimExactModes y` are orthonormal (`‖z_i‖₂ = 1` and
pairwise orthogonal). -/
theorem orthonormal_neimExactModes {k r : ℕ}
    {y : Fin k → EuclideanSpace ℝ (Fin r)} (hli : LinearIndependent ℝ y) :
    Orthonormal ℝ (neimExactModes y) :=
  (orthonormal_and_span_neimExactModesPrefix hli k le_rfl).1

/-- For any linearly independent family `y : Fin k → EuclideanSpace ℝ (Fin r)`, `neimExactModes y`
has the same linear span as `y`. -/
theorem span_neimExactModes_eq {k r : ℕ}
    {y : Fin k → EuclideanSpace ℝ (Fin r)} (hli : LinearIndependent ℝ y) :
    Submodule.span ℝ (Set.range (neimExactModes y)) = Submodule.span ℝ (Set.range y) := by
  simpa [neimExactModes_def] using (orthonormal_and_span_neimExactModesPrefix hli k le_rfl).2

/-- When `k = r` and `y : Fin r → EuclideanSpace ℝ (Fin r)` is linearly independent, the exact
constant-mode Gram–Schmidt vectors `neimExactModes y` span all of `ℝ^r`. -/
theorem span_neimExactModes_eq_top {r : ℕ}
    {y : Fin r → EuclideanSpace ℝ (Fin r)} (hli : LinearIndependent ℝ y) :
    Submodule.span ℝ (Set.range (neimExactModes y)) = ⊤ := by
  rw [span_neimExactModes_eq hli]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Submodule.eq_top_iff']
    intro x
    rw [Subsingleton.elim x 0]
    exact zero_mem _
  · have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    exact hli.span_eq_top_of_card_eq_finrank (by simp)

end GramSchmidt

/-! ### Mode-Training Loss and Parameter-Space Weighting Kernels -/

section TrainingLossAndWeights

/-- Weighted squared Euclidean training loss `∑ i : Fin m, w_t(μ_i) ‖M(ṽ_i) - z_i‖₂²` for fitting
a mode network `M : ℝ^r → ℝ^r` to targets `z_i`. -/
noncomputable def neimModeLoss {r m : ℕ}
    (w_t : Fin m → ℝ)
    (vTildes targets : Fin m → EuclideanSpace ℝ (Fin r))
    (M : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r)) : ℝ :=
  ∑ i : Fin m, w_t i * ‖M (vTildes i) - targets i‖ ^ 2

lemma neimModeLoss_def {r m : ℕ}
    (w_t : Fin m → ℝ)
    (vTildes targets : Fin m → EuclideanSpace ℝ (Fin r))
    (M : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r)) :
    neimModeLoss w_t vTildes targets M =
      ∑ i : Fin m, w_t i * ‖M (vTildes i) - targets i‖ ^ 2 := by rfl

lemma neimModeLoss_nonneg {r m : ℕ}
    {w_t : Fin m → ℝ} (hw : ∀ i : Fin m, 0 ≤ w_t i)
    (vTildes targets : Fin m → EuclideanSpace ℝ (Fin r))
    (M : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r)) :
    0 ≤ neimModeLoss w_t vTildes targets M :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- Under strictly positive training weights `w_t i > 0`, the mode-training loss vanishes if and
only if `M` matches every target `targets i` at `vTildes i`. -/
theorem neimModeLoss_eq_zero_iff {r m : ℕ}
    {w_t : Fin m → ℝ} (hw : ∀ i : Fin m, 0 < w_t i)
    (vTildes targets : Fin m → EuclideanSpace ℝ (Fin r))
    (M : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r)) :
    neimModeLoss w_t vTildes targets M = 0 ↔ ∀ i : Fin m, M (vTildes i) = targets i := by
  rw [neimModeLoss_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _))]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by simp [h i]⟩
  have hi := h i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi with hw0 | hsq
  · exact absurd hw0 (hw i).ne'
  · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Kronecker-delta weight `δ_{μ₁, μ₂}` on a parameter type `P`. -/
noncomputable def kroneckerWeight {P : Type*} (μ₁ μ₂ : P) : ℝ :=
  by classical exact if μ₁ = μ₂ then 1 else 0

lemma kroneckerWeight_def {P : Type*} [DecidableEq P] (μ₁ μ₂ : P) :
    kroneckerWeight μ₁ μ₂ = if μ₁ = μ₂ then 1 else 0 := by
  unfold kroneckerWeight; convert rfl

@[simp]
lemma kroneckerWeight_self {P : Type*} (μ : P) :
    kroneckerWeight μ μ = 1 := by
  simp [kroneckerWeight]

lemma kroneckerWeight_of_ne {P : Type*} {μ₁ μ₂ : P} (h : μ₁ ≠ μ₂) :
    kroneckerWeight μ₁ μ₂ = 0 := by
  simp [kroneckerWeight, h]

lemma kroneckerWeight_nonneg {P : Type*} (μ₁ μ₂ : P) :
    0 ≤ kroneckerWeight μ₁ μ₂ := by
  classical
  unfold kroneckerWeight
  split_ifs <;> norm_num

/-- Smooth Gaussian localized training weight `C exp(-ζ ‖μ - μ_ref‖₂²)`. -/
noncomputable def gaussianWeight {p : ℕ} (C ζ : ℝ)
    (μRef μ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  C * Real.exp (-ζ * ‖μ - μRef‖ ^ 2)

lemma gaussianWeight_def {p : ℕ} (C ζ : ℝ)
    (μRef μ : EuclideanSpace ℝ (Fin p)) :
    gaussianWeight C ζ μRef μ = C * Real.exp (-ζ * ‖μ - μRef‖ ^ 2) := by rfl

@[simp]
lemma gaussianWeight_self {p : ℕ} (C ζ : ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    gaussianWeight C ζ μ μ = C := by
  simp [gaussianWeight]

lemma gaussianWeight_pos {p : ℕ} {C : ℝ} (hC : 0 < C) (ζ : ℝ)
    (μRef μ : EuclideanSpace ℝ (Fin p)) :
    0 < gaussianWeight C ζ μRef μ :=
  mul_pos hC (Real.exp_pos _)

lemma gaussianWeight_nonneg {p : ℕ} {C : ℝ} (hC : 0 ≤ C) (ζ : ℝ)
    (μRef μ : EuclideanSpace ℝ (Fin p)) :
    0 ≤ gaussianWeight C ζ μRef μ :=
  mul_nonneg hC (Real.exp_pos _).le

/-- Radial indicator cutoff training weight equal to `1` if `‖μ - μ_ref‖₂ ≤ ρ` and `0` otherwise. -/
noncomputable def radialCutoffWeight {p : ℕ} (ρ : ℝ)
    (μRef μ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  by classical exact if ‖μ - μRef‖ ≤ ρ then 1 else 0

lemma radialCutoffWeight_nonneg {p : ℕ} (ρ : ℝ)
    (μRef μ : EuclideanSpace ℝ (Fin p)) :
    0 ≤ radialCutoffWeight ρ μRef μ := by
  classical
  unfold radialCutoffWeight
  split_ifs <;> norm_num

lemma radialCutoffWeight_self {p : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (μ : EuclideanSpace ℝ (Fin p)) :
    radialCutoffWeight ρ μ μ = 1 := by
  simp [radialCutoffWeight, hρ]

end TrainingLossAndWeights

end Papers.arxiv_2406_03562
