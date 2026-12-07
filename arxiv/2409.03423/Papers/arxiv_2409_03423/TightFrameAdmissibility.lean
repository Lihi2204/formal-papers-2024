module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najib Khachiaa, "Discrete Zak Transform and
   Multi-window Gabor Systems on Discrete Periodic Sets", arXiv:2409.03423,
   https://arxiv.org/abs/2409.03423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.ExactSystem
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Papers.arxiv_2409_03423.CompletenessCharacterization
public import Papers.arxiv_2409_03423.Defs
public import Papers.arxiv_2409_03423.ModulationSets
public import Papers.arxiv_2409_03423.PeriodCounting
public import Papers.arxiv_2409_03423.ZakTransform

/-!
# Admissibility for Complete Multi-window Gabor Systems and Tight Indicator Frames

Formalization of Theorem 3 and Proposition 3 from Section 4 of Najib Khachiaa,
*"Discrete Zak Transform and Multi-window Gabor Systems on Discrete Periodic Sets"*
(`arXiv:2409.03423v3`):

- **Theorem 3** (`\label{prop4.5}`, `exists_isCompleteFamily_gaborSystem_iff`):
  `ℓ²(𝕊)` admits a complete `L`-window Gabor system `𝒢(g, L, M, N)` if and only if
  `card(𝒦_j) ≤ qL` for all `j ∈ Fin (M / q)` (equivalently for all `j : ℤ`).
- **Proposition 3** (`\label{prop4.6}`, `exists_disjoint_sets_isTightFrame_gaborSystem_iff`):
  there exist mutually disjoint finite subsets `E_0, …, E_{L-1} ⊆ 𝕊` such that
  `𝒢({χ_{E_l}}, L, M, N)` is a tight frame for `ℓ²(𝕊)` with frame bound `M` if and only if
  `card(𝒦_j) ≤ qL` for all `j ∈ Fin (M / q)` (equivalently for all `j : ℤ`).
-/

@[expose] public section
noncomputable section

open Complex Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate Matrix lp

namespace Papers.arxiv_2409_03423

/-! ### Helper: rank of a matrix whose nonzero columns are distinct standard basis vectors -/

private theorem rank_single_cols_eq_card {α β : Type*} [Fintype β]
    [DecidableEq α] (K : Finset β)
    (idx : {k : β // k ∈ K} → α) (hinj : Function.Injective idx)
    (A : Matrix α β ℂ)
    (hcol_mem : ∀ u : {k : β // k ∈ K}, ∀ a : α, A a u.1 = (Pi.single (idx u) (1 : ℂ) : α → ℂ) a)
    (hcol_not : ∀ k : β, k ∉ K → ∀ a : α, A a k = 0) :
    A.rank = K.card := by
  classical
  let b : {k : β // k ∈ K} → (α → ℂ) := fun u ↦ Pi.single (idx u) (1 : ℂ)
  have hlin : LinearIndependent ℂ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc u₀
    have hval := congrFun hc (idx u₀)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, b] at hval
    rw [Finset.sum_eq_single u₀] at hval
    · simpa using hval
    · intro u _ hu
      have hne : idx u₀ ≠ idx u := fun h ↦ hu (hinj h).symm
      simp [Pi.single_eq_of_ne hne]
    · intro h'; exact False.elim (h' (Finset.mem_univ u₀))
  have hrange : LinearMap.range A.mulVecLin = Submodule.span ℂ (Set.range b) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      have hvec : A.mulVec x = ∑ u : {k : β // k ∈ K}, x u.1 • b u := by
        ext a
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b]
        rw [← Finset.sum_subset (Finset.subset_univ K)]
        · rw [← Finset.sum_coe_sort K (fun k ↦ A a k * x k)]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hcol_mem u a, mul_comm]
        · intro k _ hk
          rw [hcol_not k hk a, zero_mul]
      rw [Matrix.mulVecLin_apply, hvec]
      exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      refine ⟨Pi.single u.1 (1 : ℂ), ?_⟩
      ext a
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, b]
      rw [Finset.sum_eq_single u.1]
      · simp [hcol_mem u a]
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      · intro h'; exact False.elim (h' (Finset.mem_univ u.1))
  rw [Matrix.rank, hrange, finrank_span_eq_card hlin, Fintype.card_coe]

/-! ### Theorem 3 (`\label{prop4.5}`): Admissibility for complete multi-window Gabor systems -/

/-- **Theorem 3** (`khachiaa.tex` Theorem 3 / `\label{prop4.5}`):
Let `L, M, N, p, q > 0` with `gcd(p, q) = 1` and `N * q = p * M`, and let `𝕊 ⊆ ℤ` be `Nℤ`-periodic.
Then `ℓ²(𝕊)` admits a complete `L`-window Gabor system `𝒢(g, L, M, N)` if and only if
`card(𝒦_j) ≤ qL` for all `j ∈ Fin (M / q)` (equivalently, for all `j : ℤ`). -/
theorem exists_isCompleteFamily_gaborSystem_iff {L M N p q : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hratio : N * q = p * M)
    {S : Set ℤ} (hS : IsPeriodicSet N S) :
    (∃ g : Fin L → l2Subspace S, InnerProductSpace.IsCompleteFamily ℂ (gaborSystem g M N hS)) ↔
      (∀ j : Fin (M / q), (indexSetK S M p (j : ℤ)).card ≤ q * L) ∧
      (∀ j : ℤ, (indexSetK S M p j).card ≤ q * L) := by
  classical
  have h23 : (∀ j : Fin (M / q), (indexSetK S M p (j : ℤ)).card ≤ q * L) ↔
      (∀ j : ℤ, (indexSetK S M p j).card ≤ q * L) :=
    (forall_card_indexSetK_iff_fin hM hN hq hcop hratio hS (fun n ↦ n ≤ q * L)).symm
  refine ⟨?_, fun ⟨hle, _⟩ ↦ ?_⟩
  · rintro ⟨g, hcomp⟩
    suffices hfin : ∀ j : Fin (M / q), (indexSetK S M p (j : ℤ)).card ≤ q * L from
      ⟨hfin, h23.mp hfin⟩
    intro j
    have hae := ((isCompleteFamily_gaborSystem_iff hM hN hp hq hcop hratio hS g).mp
      hcomp).1 j
    have hne_ae : ¬ (∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)), False) := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ico]
      simp
    have hex : ∃ θ : ℝ,
        (zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j : ℤ) θ).rank =
          (indexSetK S M p (j : ℤ)).card := by
      by_contra hno
      push Not at hno
      exact hne_ae (hae.mono fun θ hθ ↦ hno θ hθ)
    obtain ⟨θ, hrank⟩ := hex
    rw [← hrank]
    have hle := Matrix.rank_le_card_height
      (zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j : ℤ) θ)
    simpa [Fintype.card_prod, mul_comm] using hle
  · have hfin_Ico : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp⟩
    let idx_j : ∀ j : Fin (M / q), {k : Fin p // k ∈ indexSetK S M p (j : ℤ)} → Fin L × Fin q :=
      fun j u ↦
        let m : Fin (indexSetK S M p (j : ℤ)).card := (indexSetK S M p (j : ℤ)).equivFin u
        finProdFinEquiv.symm ⟨m.1, lt_of_lt_of_le m.isLt (by rw [mul_comm]; exact hle j)⟩
    have hidx_inj : ∀ j : Fin (M / q), Function.Injective (idx_j j) := by
      intro j u₁ u₂ h
      have h1 := finProdFinEquiv.symm.injective h
      have hval : ((indexSetK S M p (j : ℤ)).equivFin u₁ : ℕ) =
          ((indexSetK S M p (j : ℤ)).equivFin u₂ : ℕ) :=
        congrArg (fun x : Fin (L * q) ↦ (x : ℕ)) h1
      exact (indexSetK S M p (j : ℤ)).equivFin.injective (Fin.ext hval)
    let Z_l : Fin L → Fin (M / q) → ℝ → Matrix (Fin q) (Fin p) ℂ := fun l j _ r k ↦
      if hk : k ∈ indexSetK S M p (j : ℤ) then
        if idx_j j ⟨k, hk⟩ = (l, r) then (1 : ℂ) else 0
      else 0
    have hex_g : ∀ l : Fin L, ∃ g_l : l2Subspace S,
        ∀ j : Fin (M / q), ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
          zakMatrixF M N p q hM hp g_l.1 (j : ℤ) θ = Z_l l j θ := by
      intro l
      obtain ⟨g_l, hg_l, _⟩ := exists_unique_l2Subspace_of_zakMatrixF hM hN hq hcop hratio hS
        (Z_l l)
        (fun j r k ↦ measurable_const)
        (fun j r k ↦ @memLp_const ℝ ℂ _ 2 ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) _
          (Z_l l j 0 r k) hfin_Ico)
        (fun j r k hk ↦ ae_of_all _ fun θ ↦ by
          dsimp only [Z_l]
          rw [dite_eq_right_iff]
          intro h
          exact False.elim (hk h))
      exact ⟨g_l, hg_l⟩
    choose g hg using hex_g
    refine ⟨g, (isCompleteFamily_gaborSystem_iff hM hN hp hq hcop hratio hS g).mpr ?_⟩
    suffices hfin : ∀ j : Fin (M / q),
        ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
          (zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j : ℤ) θ).rank =
            (indexSetK S M p (j : ℤ)).card by
      refine ⟨hfin, ?_⟩
      have hq_dvd_M : q ∣ M := hcop.symm.dvd_of_dvd_mul_left ⟨N, by linarith⟩
      have hs_pos : 0 < M / q := Nat.div_pos (Nat.le_of_dvd hM hq_dvd_M) hq
      have hs0 : ((M / q : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
      have hspos : (0 : ℤ) < ((M / q : ℕ) : ℤ) := Nat.cast_pos.mpr hs_pos
      intro j
      let r : Fin (M / q) := ⟨(j % ((M / q : ℕ) : ℤ)).toNat, by
        have h1 := Int.emod_lt_of_pos j hspos
        have h2 := Int.emod_nonneg j hs0
        omega⟩
      have hr_eq : (r : ℤ) = j % ((M / q : ℕ) : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg j hs0)
      have hj_decomp : j = (r : ℤ) + ((M / q : ℕ) : ℤ) * (j / ((M / q : ℕ) : ℤ)) := by
        have hdiv := Int.mul_ediv_add_emod j ((M / q : ℕ) : ℤ)
        rw [← hr_eq] at hdiv; linarith
      refine ae_real_of_ae_Ico_periodic (fun l θ ↦ ?_) ?_
      · rw [rank_zakMatrixG_periodic_theta]
      · filter_upwards [hfin r] with θ hθ
        rw [hj_decomp, rank_zakMatrixG_periodic_j hM hp hq hcop hratio,
          card_indexSetK_periodic hM hN hq hcop hratio hS]
        exact hθ
    intro j
    have hae_all : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
        ∀ l : Fin L, zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ = Z_l l j θ :=
      ae_all_iff.mpr fun l ↦ hg l j
    filter_upwards [hae_all] with θ hθ
    have hZG : zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j : ℤ) θ =
        Matrix.of (fun lr : Fin L × Fin q ↦ fun k : Fin p ↦ Z_l lr.1 j θ lr.2 k) := by
      ext ⟨l, r⟩ k
      simp only [zakMatrixG_apply, Matrix.of_apply]
      exact congrFun (congrFun (hθ l) r) k
    rw [hZG]
    refine rank_single_cols_eq_card (indexSetK S M p (j : ℤ)) (idx_j j) (hidx_inj j) _
      (fun u ⟨l, r⟩ ↦ ?_) (fun k hk ⟨l, r⟩ ↦ ?_)
    · simp only [Matrix.of_apply, Z_l, u.2, ↓reduceDIte]
      by_cases heq : idx_j j u = (l, r)
      · simp [heq]
      · simp [heq, Ne.symm heq]
    · dsimp only [Matrix.of_apply, Z_l]
      exact dite_eq_right_iff.mpr fun h ↦ False.elim (hk h)

/-! ### Proposition 3 (`\label{prop4.6}`): Tight Gabor frames generated by disjoint indicator
windows -/

/-- **Proposition 3** (`khachiaa.tex` Proposition 3 / `\label{prop4.6}`):
Let `L, M, N, p, q > 0` with `gcd(p, q) = 1` and `N * q = p * M`, and let `𝕊 ⊆ ℤ` be `Nℤ`-periodic.
Then there exist mutually disjoint finite subsets `E_0, …, E_{L-1} ⊆ 𝕊` such that
`𝒢({χ_{E_l}}, L, M, N)` is a tight frame for `ℓ²(𝕊)` with frame bound `M` if and only if
`card(𝒦_j) ≤ qL` for all `j ∈ Fin (M / q)` (equivalently, for all `j : ℤ`). -/
theorem exists_disjoint_sets_isTightFrame_gaborSystem_iff {L M N p q : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hratio : N * q = p * M)
    {S : Set ℤ} (hS : IsPeriodicSet N S) :
    (∃ (E : Fin L → Set ℤ) (hE_fin : ∀ l : Fin L, (E l).Finite)
      (hE_sub : ∀ l : Fin L, E l ⊆ S),
      Pairwise (Disjoint on E) ∧
      InnerProductSpace.IsTightFrame ℂ
        (gaborSystem (fun l : Fin L ↦
          (⟨finsetToLp (hE_fin l).toFinset 1,
            finsetToLp_mem_l2Subspace (fun _x hx ↦ hE_sub l ((hE_fin l).mem_toFinset.mp hx)) 1⟩ :
            l2Subspace S)) M N hS) (M : ℝ)) ↔
      (∀ j : Fin (M / q), (indexSetK S M p (j : ℤ)).card ≤ q * L) ∧
      (∀ j : ℤ, (indexSetK S M p j).card ≤ q * L) := by
  classical
  have h23 : (∀ j : Fin (M / q), (indexSetK S M p (j : ℤ)).card ≤ q * L) ↔
      (∀ j : ℤ, (indexSetK S M p j).card ≤ q * L) :=
    (forall_card_indexSetK_iff_fin hM hN hq hcop hratio hS (fun n ↦ n ≤ q * L)).symm
  refine ⟨?_, fun ⟨hle, _⟩ ↦ ?_⟩
  · rintro ⟨E, hE_fin, hE_sub, _, htf⟩
    have hcomp : InnerProductSpace.IsCompleteFamily ℂ
        (gaborSystem (fun l : Fin L ↦
          (⟨finsetToLp (hE_fin l).toFinset 1,
            finsetToLp_mem_l2Subspace (fun x hx ↦ hE_sub l ((hE_fin l).mem_toFinset.mp hx)) 1⟩ :
            l2Subspace S)) M N hS) :=
      InnerProductSpace.isCompleteFamily_iff.mpr
        (InnerProductSpace.isTightFrame_iff.mp htf).dense_span_range
    exact (exists_isCompleteFamily_gaborSystem_iff hM hN hp hq hcop hratio hS).mp ⟨_, hcomp⟩
  · have hq_dvd_M : q ∣ M := hcop.symm.dvd_of_dvd_mul_left ⟨N, by linarith⟩
    set s : ℕ := M / q
    have hs_pos : 0 < s := Nat.div_pos (Nat.le_of_dvd hM hq_dvd_M) hq
    have hs0 : (s : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
    have hspos : (0 : ℤ) < (s : ℤ) := Nat.cast_pos.mpr hs_pos
    have hM_eq : M = s * q := (Nat.div_mul_cancel hq_dvd_M).symm
    have hN_eq : N = s * p := by
      have : N * q = (s * p) * q := by
        calc N * q = p * M := hratio
          _ = p * (s * q) := by rw [hM_eq]
          _ = (s * p) * q := by ring
      exact Nat.eq_of_mul_eq_mul_right hq this
    have hM_z : (M : ℤ) = (s : ℤ) * (q : ℤ) := by exact_mod_cast hM_eq
    have hN_z : (N : ℤ) = (s : ℤ) * (p : ℤ) := by exact_mod_cast hN_eq
    have hM0 : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
    have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
    have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    let win_l : ∀ j : Fin s, {k : Fin p // k ∈ indexSetK S M p (j : ℤ)} → Fin L := fun j u ↦
      let m : Fin (indexSetK S M p (j : ℤ)).card := (indexSetK S M p (j : ℤ)).equivFin u
      ⟨m.1 / q, (Nat.div_lt_iff_lt_mul hq).mpr
        (lt_of_lt_of_le m.isLt (by rw [mul_comm]; exact hle j))⟩
    let rem_r : ∀ j : Fin s, {k : Fin p // k ∈ indexSetK S M p (j : ℤ)} → Fin q := fun j u ↦
      let m : Fin (indexSetK S M p (j : ℤ)).card := (indexSetK S M p (j : ℤ)).equivFin u
      ⟨m.1 % q, Nat.mod_lt m.1 hq⟩
    let pt : ∀ j : Fin s, {k : Fin p // k ∈ indexSetK S M p (j : ℤ)} → ℤ := fun j u ↦
      (j : ℤ) + (u.1 : ℤ) * (M : ℤ) - (rem_r j u : ℤ) * (N : ℤ)
    have hmod_N_inj : ∀ (j₁ : Fin s) (u₁ : {k : Fin p // k ∈ indexSetK S M p (j₁ : ℤ)})
        (j₂ : Fin s) (u₂ : {k : Fin p // k ∈ indexSetK S M p (j₂ : ℤ)}),
        (N : ℤ) ∣ pt j₁ u₁ - pt j₂ u₂ → j₁ = j₂ ∧ u₁.1 = u₂.1 := by
      intro j₁ u₁ j₂ u₂ hdvd
      have hrew : pt j₁ u₁ - pt j₂ u₂ =
          ((j₁ : ℤ) - (j₂ : ℤ)) +
            (s : ℤ) * (((u₁.1 : ℤ) - (u₂.1 : ℤ)) * (q : ℤ) -
              ((rem_r j₁ u₁ : ℤ) - (rem_r j₂ u₂ : ℤ)) * (p : ℤ)) := by
        dsimp only [pt]; rw [hM_z, hN_z]; ring
      have hdvd_s : (s : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) := by
        have h1 : (s : ℤ) ∣ pt j₁ u₁ - pt j₂ u₂ := dvd_trans ⟨(p : ℤ), hN_z⟩ hdvd
        rw [hrew] at h1
        exact (dvd_add_left (dvd_mul_right _ _)).mp h1
      obtain ⟨c, hc⟩ := hdvd_s
      have hc0 : c = 0 := by
        by_contra hne
        rcases lt_trichotomy c 0 with hneg | rfl | hpos
        · have : (s : ℤ) * c ≤ (s : ℤ) * (-1) :=
            mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg s)
          have hj₁ : (0 : ℤ) ≤ (j₁ : ℤ) := Nat.cast_nonneg _
          have hj₂ : (j₂ : ℤ) < (s : ℤ) := Nat.cast_lt.mpr j₂.isLt
          linarith
        · exact hne rfl
        · have : (s : ℤ) * 1 ≤ (s : ℤ) * c :=
            mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg s)
          have hj₁ : (j₁ : ℤ) < (s : ℤ) := Nat.cast_lt.mpr j₁.isLt
          have hj₂ : (0 : ℤ) ≤ (j₂ : ℤ) := Nat.cast_nonneg _
          linarith
      subst hc0
      rw [mul_zero] at hc
      have hj_eq : j₁ = j₂ := Fin.ext (Nat.cast_injective (R := ℤ) (by linarith))
      subst hj_eq
      rw [hrew, sub_self, zero_add, hN_z] at hdvd
      have hdvd_p : (p : ℤ) ∣ ((u₁.1 : ℤ) - (u₂.1 : ℤ)) * (q : ℤ) -
          ((rem_r j₁ u₁ : ℤ) - (rem_r j₁ u₂ : ℤ)) * (p : ℤ) :=
        (mul_dvd_mul_iff_left hs0).mp hdvd
      have hdvd_uq : (p : ℤ) ∣ ((u₁.1 : ℤ) - (u₂.1 : ℤ)) * (q : ℤ) :=
        (dvd_sub_left (dvd_mul_left _ _)).mp hdvd_p
      have hdvd_u : (p : ℤ) ∣ (u₁.1 : ℤ) - (u₂.1 : ℤ) :=
        Int.natAbs_dvd_natAbs.mp (hcop.dvd_of_dvd_mul_right
          (by simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvd_uq))
      obtain ⟨d, hd⟩ := hdvd_u
      have hd0 : d = 0 := by
        by_contra hne
        rcases lt_trichotomy d 0 with hneg | rfl | hpos
        · have : (p : ℤ) * d ≤ (p : ℤ) * (-1) :=
            mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg p)
          have hu₁ : (0 : ℤ) ≤ (u₁.1 : ℤ) := Nat.cast_nonneg _
          have hu₂ : (u₂.1 : ℤ) < (p : ℤ) := Nat.cast_lt.mpr u₂.1.isLt
          linarith
        · exact hne rfl
        · have : (p : ℤ) * 1 ≤ (p : ℤ) * d :=
            mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg p)
          have hu₁ : (u₁.1 : ℤ) < (p : ℤ) := Nat.cast_lt.mpr u₁.1.isLt
          have hu₂ : (0 : ℤ) ≤ (u₂.1 : ℤ) := Nat.cast_nonneg _
          linarith
      subst hd0
      rw [mul_zero] at hd
      exact ⟨rfl, Fin.ext (Nat.cast_injective (R := ℤ) (by linarith))⟩
    let E_fin : Fin L → Finset ℤ := fun l ↦
      (Finset.univ (α := Fin s) ×ˢ Finset.univ (α := Fin p)).biUnion fun jk ↦
        if hk : jk.2 ∈ indexSetK S M p (jk.1 : ℤ) then
          if win_l jk.1 ⟨jk.2, hk⟩ = l then {pt jk.1 ⟨jk.2, hk⟩} else ∅
        else ∅
    have hmem_E_fin : ∀ (l : Fin L) (x : ℤ),
        x ∈ E_fin l ↔ ∃ (j : Fin s) (u : {k : Fin p // k ∈ indexSetK S M p (j : ℤ)}),
          win_l j u = l ∧ pt j u = x := by
      intro l x
      simp only [E_fin, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, and_self, true_and,
        Prod.exists]
      refine ⟨?_, ?_⟩
      · rintro ⟨j, k, hx⟩
        split_ifs at hx with hk hl
        · rw [Finset.mem_singleton] at hx
          exact ⟨j, ⟨k, hk⟩, hl, hx.symm⟩
        · simp at hx
        · simp at hx
      · rintro ⟨j, u, hl, rfl⟩
        refine ⟨j, u.1, ?_⟩
        simp [u.2, hl]
    let E : Fin L → Set ℤ := fun l ↦ (E_fin l : Set ℤ)
    have hE_fin : ∀ l : Fin L, (E l).Finite := fun l ↦ (E_fin l).finite_toSet
    have hE_sub : ∀ l : Fin L, E l ⊆ S := by
      intro l x hx
      obtain ⟨j, u, _, rfl⟩ := (hmem_E_fin l x).mp hx
      exact hS.sub_int_mul (mem_indexSetK_iff.mp u.2) (rem_r j u : ℤ)
    have hdisj : Pairwise (Disjoint on E) := by
      intro l₁ l₂ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨j₁, u₁, hl₁, rfl⟩ := (hmem_E_fin l₁ x).mp hx₁
      obtain ⟨j₂, u₂, hl₂, hpt_eq⟩ := (hmem_E_fin l₂ _).mp hx₂
      have hdvd : (N : ℤ) ∣ pt j₁ u₁ - pt j₂ u₂ := by rw [hpt_eq, sub_self]; exact dvd_zero _
      obtain ⟨rfl, hu_eq⟩ := hmod_N_inj j₁ u₁ j₂ u₂ hdvd
      have hu : u₁ = u₂ := Subtype.ext hu_eq
      subst hu
      exact hne (hl₁.symm.trans hl₂)
    have hE_mod_M : ∀ l : Fin L, ∃ B ⊆ Set.Ico (0 : ℤ) M, IsCongruentMod M (E l) B := by
      intro l
      rw [isCongruentMod_subset_Ico_iff hM (E l)]
      intro x₁ hx₁ x₂ hx₂ hmod
      obtain ⟨j₁, u₁, hl₁, rfl⟩ := (hmem_E_fin l x₁).mp hx₁
      obtain ⟨j₂, u₂, hl₂, rfl⟩ := (hmem_E_fin l x₂).mp hx₂
      have hdvd : (M : ℤ) ∣ pt j₁ u₁ - pt j₂ u₂ :=
        Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
      have hrew : pt j₁ u₁ - pt j₂ u₂ =
          ((j₁ : ℤ) - (j₂ : ℤ)) +
            (s : ℤ) * (((u₁.1 : ℤ) - (u₂.1 : ℤ)) * (q : ℤ) -
              ((rem_r j₁ u₁ : ℤ) - (rem_r j₂ u₂ : ℤ)) * (p : ℤ)) := by
        dsimp only [pt]; rw [hM_z, hN_z]; ring
      have hdvd_s : (s : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) := by
        have h1 : (s : ℤ) ∣ pt j₁ u₁ - pt j₂ u₂ := dvd_trans ⟨(q : ℤ), hM_z⟩ hdvd
        rw [hrew] at h1
        exact (dvd_add_left (dvd_mul_right _ _)).mp h1
      obtain ⟨c, hc⟩ := hdvd_s
      have hc0 : c = 0 := by
        by_contra hne
        rcases lt_trichotomy c 0 with hneg | rfl | hpos
        · have : (s : ℤ) * c ≤ (s : ℤ) * (-1) :=
            mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg s)
          have hj₁ : (0 : ℤ) ≤ (j₁ : ℤ) := Nat.cast_nonneg _
          have hj₂ : (j₂ : ℤ) < (s : ℤ) := Nat.cast_lt.mpr j₂.isLt
          linarith
        · exact hne rfl
        · have : (s : ℤ) * 1 ≤ (s : ℤ) * c :=
            mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg s)
          have hj₁ : (j₁ : ℤ) < (s : ℤ) := Nat.cast_lt.mpr j₁.isLt
          have hj₂ : (0 : ℤ) ≤ (j₂ : ℤ) := Nat.cast_nonneg _
          linarith
      subst hc0
      rw [mul_zero] at hc
      have hj_eq : j₁ = j₂ := Fin.ext (Nat.cast_injective (R := ℤ) (by linarith))
      subst hj_eq
      rw [hrew, sub_self, zero_add, hM_z] at hdvd
      have hdvd_q : (q : ℤ) ∣ ((u₁.1 : ℤ) - (u₂.1 : ℤ)) * (q : ℤ) -
          ((rem_r j₁ u₁ : ℤ) - (rem_r j₁ u₂ : ℤ)) * (p : ℤ) :=
        (mul_dvd_mul_iff_left hs0).mp hdvd
      have hdvd_rp : (q : ℤ) ∣ ((rem_r j₁ u₁ : ℤ) - (rem_r j₁ u₂ : ℤ)) * (p : ℤ) :=
        (dvd_sub_right (dvd_mul_left _ _)).mp hdvd_q
      have hdvd_r : (q : ℤ) ∣ (rem_r j₁ u₁ : ℤ) - (rem_r j₁ u₂ : ℤ) :=
        Int.natAbs_dvd_natAbs.mp (hcop.symm.dvd_of_dvd_mul_right
          (by simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvd_rp))
      obtain ⟨d, hd⟩ := hdvd_r
      have hd0 : d = 0 := by
        by_contra hne
        rcases lt_trichotomy d 0 with hneg | rfl | hpos
        · have : (q : ℤ) * d ≤ (q : ℤ) * (-1) :=
            mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg q)
          have hr₁ : (0 : ℤ) ≤ (rem_r j₁ u₁ : ℤ) := Nat.cast_nonneg _
          have hr₂ : (rem_r j₁ u₂ : ℤ) < (q : ℤ) := Nat.cast_lt.mpr (rem_r j₁ u₂).isLt
          linarith
        · exact hne rfl
        · have : (q : ℤ) * 1 ≤ (q : ℤ) * d :=
            mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg q)
          have hr₁ : (rem_r j₁ u₁ : ℤ) < (q : ℤ) := Nat.cast_lt.mpr (rem_r j₁ u₁).isLt
          have hr₂ : (0 : ℤ) ≤ (rem_r j₁ u₂ : ℤ) := Nat.cast_nonneg _
          linarith
      subst hd0
      rw [mul_zero] at hd
      have hr_eq : (rem_r j₁ u₁).1 = (rem_r j₁ u₂).1 :=
        Nat.cast_injective (R := ℤ) (by linarith)
      have hl_eq : (win_l j₁ u₁).1 = (win_l j₁ u₂).1 := congrArg Fin.val (hl₁.trans hl₂.symm)
      dsimp only [rem_r] at hr_eq
      dsimp only [win_l] at hl_eq
      have hm_eq : ((indexSetK S M p (j₁ : ℤ)).equivFin u₁).1 =
          ((indexSetK S M p (j₁ : ℤ)).equivFin u₂).1 := by
        calc ((indexSetK S M p (j₁ : ℤ)).equivFin u₁).1
            = q * (((indexSetK S M p (j₁ : ℤ)).equivFin u₁).1 / q) +
                ((indexSetK S M p (j₁ : ℤ)).equivFin u₁).1 % q := (Nat.div_add_mod _ _).symm
          _ = q * (((indexSetK S M p (j₁ : ℤ)).equivFin u₂).1 / q) +
                ((indexSetK S M p (j₁ : ℤ)).equivFin u₂).1 % q := by rw [hl_eq, hr_eq]
          _ = ((indexSetK S M p (j₁ : ℤ)).equivFin u₂).1 := Nat.div_add_mod _ _
      have hu : u₁ = u₂ := (indexSetK S M p (j₁ : ℤ)).equivFin.injective (Fin.ext hm_eq)
      subst hu
      rfl
    let U : Set ℤ := ⋃ l : Fin L, E l
    have hU_bij : ∃ ψ : (Σ j : Fin s, {k : Fin p // k ∈ indexSetK S M p (j : ℤ)}) ≃ U,
        ∀ ju, (ψ ju : ℤ) = pt ju.1 ju.2 := by
      let ψ_to : (Σ j : Fin s, {k : Fin p // k ∈ indexSetK S M p (j : ℤ)}) → U := fun ju ↦
        ⟨pt ju.1 ju.2,
          Set.mem_iUnion.mpr ⟨win_l ju.1 ju.2, (hmem_E_fin _ _).mpr ⟨ju.1, ju.2, rfl, rfl⟩⟩⟩
      refine ⟨Equiv.ofBijective ψ_to ⟨?_, ?_⟩, fun _ ↦ rfl⟩
      · intro ju₁ ju₂ heq
        have hpt : pt ju₁.1 ju₁.2 = pt ju₂.1 ju₂.2 := congrArg Subtype.val heq
        have hdvd : (N : ℤ) ∣ pt ju₁.1 ju₁.2 - pt ju₂.1 ju₂.2 := by
          rw [hpt, sub_self]; exact dvd_zero _
        obtain ⟨hj_eq, hu_eq⟩ := hmod_N_inj ju₁.1 ju₁.2 ju₂.1 ju₂.2 hdvd
        rcases ju₁ with ⟨j₁, u₁⟩
        rcases ju₂ with ⟨j₂, u₂⟩
        dsimp only at hj_eq hu_eq
        subst hj_eq
        have hu : u₁ = u₂ := Subtype.ext hu_eq
        subst hu
        rfl
      · rintro ⟨x, hxU⟩
        obtain ⟨l, hxl⟩ := Set.mem_iUnion.mp hxU
        obtain ⟨j, u, _, rfl⟩ := (hmem_E_fin l x).mp hxl
        exact ⟨⟨j, u⟩, rfl⟩
    obtain ⟨ψ_U, hψ_U⟩ := hU_bij
    have hU_fin : U.Finite := Set.finite_iUnion hE_fin
    have hN_pos_z : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN
    let modN_map : U → periodSection N S := fun x ↦
      ⟨⟨((x : ℤ) % (N : ℤ)).toNat, by
        have h1 := Int.emod_lt_of_pos (x : ℤ) hN_pos_z
        have h2 := Int.emod_nonneg (x : ℤ) hN0
        omega⟩, by
        rw [mem_periodSection_iff]
        have hcast : (((((x : ℤ) % (N : ℤ)).toNat : ℕ) : ℤ)) = (x : ℤ) % (N : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg (x : ℤ) hN0)
        rw [hcast]
        have hdiv := Int.mul_ediv_add_emod (x : ℤ) (N : ℤ)
        have hsub : (x : ℤ) % (N : ℤ) = (x : ℤ) - ((x : ℤ) / (N : ℤ)) * (N : ℤ) := by linarith
        rw [hsub]
        obtain ⟨l, hxl⟩ := Set.mem_iUnion.mp x.2
        exact hS.sub_int_mul (hE_sub l hxl) ((x : ℤ) / (N : ℤ))⟩
    have hmodN_inj : Function.Injective modN_map := by
      intro x₁ x₂ heq
      have hrem : (x₁ : ℤ) % (N : ℤ) = (x₂ : ℤ) % (N : ℤ) := by
        have h1 : (((((x₁ : ℤ) % (N : ℤ)).toNat : ℕ) : ℤ)) =
            (((((x₂ : ℤ) % (N : ℤ)).toNat : ℕ) : ℤ)) :=
          congrArg (fun m : periodSection N S ↦ (m.1 : ℤ)) heq
        rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hN0),
          Int.toNat_of_nonneg (Int.emod_nonneg _ hN0)] at h1
      have hdvd : (N : ℤ) ∣ (x₁ : ℤ) - (x₂ : ℤ) :=
        Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hrem, sub_self, Int.zero_emod])
      obtain ⟨ju₁, hju₁⟩ := ψ_U.surjective x₁
      obtain ⟨ju₂, hju₂⟩ := ψ_U.surjective x₂
      rw [← hju₁, ← hju₂, hψ_U, hψ_U] at hdvd
      obtain ⟨hj_eq, hu_eq⟩ := hmod_N_inj ju₁.1 ju₁.2 ju₂.1 ju₂.2 hdvd
      have hju_eq : ju₁ = ju₂ := by
        rcases ju₁ with ⟨j₁, u₁⟩
        rcases ju₂ with ⟨j₂, u₂⟩
        dsimp only at hj_eq hu_eq
        subst hj_eq
        have hu : u₁ = u₂ := Subtype.ext hu_eq
        subst hu
        rfl
      rw [← hju₁, ← hju₂, hju_eq]
    have hcard_U : Fintype.card U = Fintype.card (periodSection N S) := by
      rw [← Fintype.card_congr ψ_U, Fintype.card_sigma, Fintype.card_coe]
      simp only [Fintype.card_coe]
      exact (card_periodSection_eq_sum_card_indexSetK hM hN hp hq hcop hratio hS).symm
    have hmodN_bij : Function.Bijective modN_map :=
      (Fintype.bijective_iff_injective_and_card modN_map).mpr ⟨hmodN_inj, hcard_U⟩
    obtain ⟨equiv_S, hequiv_S⟩ : ∃ e : U × ℤ ≃ S,
        ∀ yn : U × ℤ, (e yn : ℤ) = (yn.1 : ℤ) + yn.2 * (N : ℤ) := by
      refine ⟨{ toFun := fun ⟨x, n⟩ ↦
                  ⟨(x : ℤ) + n * (N : ℤ), by
                    obtain ⟨l, hxl⟩ := Set.mem_iUnion.mp x.2
                    exact hS.add_int_mul (hE_sub l hxl) n⟩
                invFun := fun y ↦
                  let m_y : periodSection N S :=
                    ⟨⟨((y : ℤ) % (N : ℤ)).toNat, by
                      have h1 := Int.emod_lt_of_pos (y : ℤ) hN_pos_z
                      have h2 := Int.emod_nonneg (y : ℤ) hN0
                      omega⟩, by
                      rw [mem_periodSection_iff]
                      have hcast : (((((y : ℤ) % (N : ℤ)).toNat : ℕ) : ℤ)) = (y : ℤ) % (N : ℤ) :=
                        Int.toNat_of_nonneg (Int.emod_nonneg (y : ℤ) hN0)
                      rw [hcast]
                      have hdiv := Int.mul_ediv_add_emod (y : ℤ) (N : ℤ)
                      have hsub : (y : ℤ) % (N : ℤ) = (y : ℤ) - ((y : ℤ) / (N : ℤ)) * (N : ℤ) := by
                        linarith
                      rw [hsub]
                      exact hS.sub_int_mul y.2 ((y : ℤ) / (N : ℤ))⟩
                  let x : U := (Equiv.ofBijective modN_map hmodN_bij).symm m_y
                  ⟨x, ((y : ℤ) - (x : ℤ)) / (N : ℤ)⟩
                left_inv := fun ⟨x, n⟩ ↦ by
                  let m_x : periodSection N S :=
                    ⟨⟨(((x : ℤ) + n * (N : ℤ)) % (N : ℤ)).toNat, by
                      have h1 := Int.emod_lt_of_pos ((x : ℤ) + n * (N : ℤ)) hN_pos_z
                      have h2 := Int.emod_nonneg ((x : ℤ) + n * (N : ℤ)) hN0
                      omega⟩, by
                      rw [mem_periodSection_iff]
                      have hcast : ((((((x : ℤ) + n * (N : ℤ)) % (N : ℤ)).toNat : ℕ) : ℤ)) =
                          ((x : ℤ) + n * (N : ℤ)) % (N : ℤ) :=
                        Int.toNat_of_nonneg (Int.emod_nonneg _ hN0)
                      rw [hcast]
                      have hdiv := Int.mul_ediv_add_emod ((x : ℤ) + n * (N : ℤ)) (N : ℤ)
                      have hsub : ((x : ℤ) + n * (N : ℤ)) % (N : ℤ) =
                          ((x : ℤ) + n * (N : ℤ)) -
                            (((x : ℤ) + n * (N : ℤ)) / (N : ℤ)) * (N : ℤ) := by
                        linarith
                      rw [hsub]
                      obtain ⟨l, hxl⟩ := Set.mem_iUnion.mp x.2
                      exact hS.sub_int_mul (hS.add_int_mul (hE_sub l hxl) n) _⟩
                  have hmod_eq : modN_map x = m_x := by
                    ext1
                    ext1
                    simp [modN_map, m_x, Int.add_mul_emod_self_right]
                  have hx_back : (Equiv.ofBijective modN_map hmodN_bij).symm m_x = x := by
                    rw [← hmod_eq]
                    exact (Equiv.ofBijective modN_map hmodN_bij).symm_apply_apply x
                  dsimp only
                  change ((Equiv.ofBijective modN_map hmodN_bij).symm m_x,
                    ((x : ℤ) + n * (N : ℤ) - ↑((Equiv.ofBijective modN_map hmodN_bij).symm m_x)) /
                      (N : ℤ)) = (x, n)
                  rw [hx_back]
                  ext
                  · rfl
                  · dsimp only
                    simp [Int.mul_ediv_cancel _ hN0]
                right_inv := fun y ↦ by
                  dsimp only
                  set x : U := (Equiv.ofBijective modN_map hmodN_bij).symm _
                  have hmod_x : modN_map x = _ :=
                    (Equiv.ofBijective modN_map hmodN_bij).apply_symm_apply _
                  have hrem : (x : ℤ) % (N : ℤ) = (y : ℤ) % (N : ℤ) := by
                    have h1 : (((((x : ℤ) % (N : ℤ)).toNat : ℕ) : ℤ)) =
                        (((((y : ℤ) % (N : ℤ)).toNat : ℕ) : ℤ)) :=
                      congrArg (fun m : periodSection N S ↦ (m.1 : ℤ)) hmod_x
                    rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hN0),
                      Int.toNat_of_nonneg (Int.emod_nonneg _ hN0)] at h1
                  have hdvd : (N : ℤ) ∣ (y : ℤ) - (x : ℤ) := Int.dvd_iff_emod_eq_zero.mpr
                    (by rw [Int.sub_emod, hrem, sub_self, Int.zero_emod])
                  ext
                  dsimp only
                  rw [Int.ediv_mul_cancel hdvd]
                  ring }, fun _ ↦ rfl⟩
    have hU_tf := (characterization_modulate_iUnion hM hE_fin hdisj).1.mpr
      ((characterization_modulate_iUnion hM hE_fin hdisj).2.1.mpr hE_mod_M)
    let g_ind : Fin L → l2Subspace S := fun l ↦
      ⟨finsetToLp (hE_fin l).toFinset 1,
        finsetToLp_mem_l2Subspace (fun x hx ↦ hE_sub l ((hE_fin l).mem_toFinset.mp hx)) 1⟩
    refine ⟨E, hE_fin, hE_sub, hdisj, ?_⟩
    rw [InnerProductSpace.isTightFrame_iff, InnerProductSpace.isHilbertFrame_iff]
    refine ⟨by positivity, le_rfl, fun f ↦ ?_⟩
    let a_seq : ℤ → ℂ := fun y ↦ f.1 y
    let slice : ℤ → l2Subspace U := fun n ↦
      ⟨⟨fun x : ℤ ↦ if x ∈ U then a_seq (x + n * (N : ℤ)) else 0, by
          have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
          refine memℓp_gen ?_
          rw [h2]
          have hs := (lp.memℓp f.1).summable (by rw [h2]; positivity)
          rw [h2] at hs
          refine ((Equiv.addRight (n * (N : ℤ))).summable_iff.mpr hs).of_nonneg_of_le
            (fun _ ↦ by positivity) (fun x ↦ ?_)
          by_cases hxU : x ∈ U <;> simp [hxU, a_seq]⟩,
        fun x hxU ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hxU h)⟩
    have hslice_norm : ∀ n : ℤ, ‖slice n‖ ^ 2 = ∑ x : U, ‖a_seq ((x : ℤ) + n * (N : ℤ))‖ ^ 2 := by
      intro n
      change ‖(slice n).1‖ ^ 2 = _
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (slice n).1
      rw [h2] at hn
      simp only [Real.rpow_two] at hn
      rw [hn, tsum_eq_sum (s := hU_fin.toFinset)]
      · rw [← Finset.sum_coe_sort hU_fin.toFinset (fun x : ℤ ↦ ‖(slice n).1 x‖ ^ 2)]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x ↦ hU_fin.mem_toFinset)
          _ _ fun x ↦ ?_
        have hxU : (x : ℤ) ∈ U := hU_fin.mem_toFinset.mp x.2
        simp [slice, hxU]
      · intro x hx
        have hnx : x ∉ U := fun h ↦ hx (hU_fin.mem_toFinset.mpr h)
        simp [slice, hnx]
    have hsumm_prod :
        Summable (fun p_yn : U × ℤ ↦ ‖a_seq ((p_yn.1 : ℤ) + p_yn.2 * (N : ℤ))‖ ^ 2) := by
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      have hs := (lp.memℓp f.1).summable (by rw [h2]; positivity)
      rw [h2] at hs
      simp only [Real.rpow_two] at hs
      have hs' : Summable (fun y : S ↦ ‖a_seq (y : ℤ)‖ ^ 2) := hs.subtype (· ∈ S)
      have hcomp := (equiv_S.summable_iff (f := fun y : S ↦ ‖a_seq (y : ℤ)‖ ^ 2)).mpr hs'
      refine hcomp.congr fun yn ↦ ?_
      simp [hequiv_S yn]
    have hsumm_slice : ∀ x : U, Summable (fun n : ℤ ↦ ‖a_seq ((x : ℤ) + n * (N : ℤ))‖ ^ 2) := by
      intro x
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      have hs := (lp.memℓp f.1).summable (by rw [h2]; positivity)
      rw [h2] at hs
      simp only [Real.rpow_two] at hs
      change Summable (fun y : ℤ ↦ ‖a_seq y‖ ^ 2) at hs
      exact hs.comp_injective fun n₁ n₂ h ↦ mul_right_cancel₀ hN0 (add_left_cancel h)
    have hnorm_f : ‖f‖ ^ 2 = ∑' n : ℤ, ‖slice n‖ ^ 2 := by
      change ‖f.1‖ ^ 2 = ∑' n : ℤ, ‖slice n‖ ^ 2
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) f.1
      rw [h2] at hn
      simp only [Real.rpow_two] at hn
      rw [hn]
      have htsum_S : (∑' y : ℤ, ‖a_seq y‖ ^ 2) = ∑' y : S, ‖a_seq (y : ℤ)‖ ^ 2 := by
        rw [← tsum_subtype_eq_of_support_subset (s := S) (fun y hy ↦ by
          by_contra hyS
          exact hy (by simp [a_seq, f.2 y hyS]))]
      change (∑' y : ℤ, ‖a_seq y‖ ^ 2) = _
      rw [htsum_S, ← equiv_S.tsum_eq (fun y : S ↦ ‖a_seq (y : ℤ)‖ ^ 2)]
      simp_rw [hequiv_S]
      rw [hsumm_prod.tsum_prod, tsum_fintype,
        ← Summable.tsum_finsetSum (fun x _ ↦ hsumm_slice x)]
      refine tsum_congr fun n ↦ (hslice_norm n).symm
    have hinner_slice : ∀ (l : Fin L) (m : Fin M) (n : ℤ),
        ⟪gaborSystem g_ind M N hS ⟨m, n, l⟩, f⟫_ℂ =
          star (unitExp (((m : ℤ) : ℝ) * ((n * (N : ℤ) : ℤ) : ℝ) / (M : ℝ))) *
            ⟪modulateSubspace M U (m : ℤ)
              ⟨(indicatorSubspace (hE_fin l)).1, fun j hj ↦ by
                rw [indicatorSubspace_apply,
                  ite_eq_right_iff.mpr fun hjE ↦ False.elim (hj (Set.mem_iUnion.mpr ⟨l, hjE⟩))]⟩,
              slice n⟫_ℂ := by
      intro l m n
      change ⟪modulateOp M (m : ℤ) (translateOp N n (g_ind l).1), f.1⟫_ℂ =
        star (unitExp (((m : ℤ) : ℝ) * ((n * (N : ℤ) : ℤ) : ℝ) / (M : ℝ))) *
          ⟪modulateOp M (m : ℤ) (indicatorSubspace (hE_fin l)).1, (slice n).1⟫_ℂ
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
        ← (Equiv.addRight (n * (N : ℤ))).tsum_eq
          (fun y : ℤ ↦ ⟪modulateOp M (m : ℤ) (translateOp N n (g_ind l).1) y, f.1 y⟫_ℂ),
        ← tsum_mul_left]
      refine tsum_congr fun x ↦ ?_
      simp only [Equiv.coe_addRight, modulateOp_apply, translateOp_apply, add_sub_cancel_right,
        g_ind, finsetToLp_apply, indicatorSubspace_apply, slice]
      by_cases hxE : x ∈ E l
      · have hxE' : x ∈ (hE_fin l).toFinset := (hE_fin l).mem_toFinset.mpr hxE
        have hxU : x ∈ U := Set.mem_iUnion.mpr ⟨l, hxE⟩
        simp only [hxE, hxE', hxU, ↓reduceIte, Pi.one_apply, mul_one]
        have hexp : unitExp (((m : ℤ) : ℝ) * ((x + n * (N : ℤ) : ℤ) : ℝ) / (M : ℝ)) =
            unitExp (((m : ℤ) : ℝ) * ((n * (N : ℤ) : ℤ) : ℝ) / (M : ℝ)) *
              unitExp (((m : ℤ) : ℝ) * (x : ℝ) / (M : ℝ)) := by
          rw [← unitExp_add]; congr 1; push_cast; ring
        rw [hexp]
        exact inner_smul_left _ _ _
      · have hxE' : x ∉ (hE_fin l).toFinset := fun h ↦ hxE ((hE_fin l).mem_toFinset.mp h)
        simp [hxE, a_seq]
    let e_all : Fin M × ℤ × Fin L ≃ ℤ × (Fin L × Fin M) :=
      { toFun := fun ⟨m, n, l⟩ ↦ ⟨n, ⟨l, m⟩⟩
        invFun := fun ⟨n, ⟨l, m⟩⟩ ↦ ⟨m, n, l⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    have hslice_frame : ∀ n : ℤ,
        (∑' lm : Fin L × Fin M, ‖⟪gaborSystem g_ind M N hS ⟨lm.2, n, lm.1⟩, f⟫_ℂ‖ ^ 2) =
          (M : ℝ) * ‖slice n‖ ^ 2 := by
      intro n
      simp_rw [hinner_slice, norm_mul, norm_star, norm_unitExp, one_mul]
      have htf_n := ((InnerProductSpace.isHilbertFrame_iff.mp
        (InnerProductSpace.isTightFrame_iff.mp hU_tf)).2.2 (slice n))
      exact le_antisymm htf_n.2.2 htf_n.2.1
    have hsumm_n : Summable (fun n : ℤ ↦
        ∑' lm : Fin L × Fin M, ‖⟪gaborSystem g_ind M N hS ⟨lm.2, n, lm.1⟩, f⟫_ℂ‖ ^ 2) := by
      simp_rw [hslice_frame]
      have hs_f : Summable (fun n : ℤ ↦ ‖slice n‖ ^ 2) := by
        simp_rw [hslice_norm]
        exact summable_sum fun x _ ↦ hsumm_slice x
      exact hs_f.mul_left (M : ℝ)
    have hsumm_prod_all : Summable (fun p_nlm : ℤ × (Fin L × Fin M) ↦
        ‖⟪gaborSystem g_ind M N hS (e_all.symm p_nlm), f⟫_ℂ‖ ^ 2) :=
      (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr
        ⟨fun _ ↦ (hasSum_fintype _).summable, hsumm_n⟩
    have hsumm_all : Summable (fun idx : Fin M × ℤ × Fin L ↦
        ‖⟪gaborSystem g_ind M N hS idx, f⟫_ℂ‖ ^ 2) :=
      (e_all.symm.summable_iff
        (f := fun idx : Fin M × ℤ × Fin L ↦ ‖⟪gaborSystem g_ind M N hS idx, f⟫_ℂ‖ ^ 2)).mp
        hsumm_prod_all
    have hframe_eq : (∑' idx : Fin M × ℤ × Fin L,
        ‖⟪gaborSystem g_ind M N hS idx, f⟫_ℂ‖ ^ 2) = (M : ℝ) * ‖f‖ ^ 2 := by
      rw [← e_all.symm.tsum_eq
        (fun idx : Fin M × ℤ × Fin L ↦ ‖⟪gaborSystem g_ind M N hS idx, f⟫_ℂ‖ ^ 2),
        hsumm_prod_all.tsum_prod]
      refine (tsum_congr fun n ↦ hslice_frame n).trans ?_
      rw [tsum_mul_left, ← hnorm_f]
    exact ⟨hsumm_all, le_of_eq hframe_eq.symm, le_of_eq hframe_eq⟩

end Papers.arxiv_2409_03423
