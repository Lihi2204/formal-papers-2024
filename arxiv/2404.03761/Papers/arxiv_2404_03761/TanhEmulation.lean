module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ben Adcock, Simone Brugiapaglia, Nick Dexter, and Sebastian Moraga,
"Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks",
arXiv:2404.03761 (v1), https://arxiv.org/abs/2404.03761. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2404_03761.TanhBasics

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.Polynomial

/-!
# Tanh DNN Polynomial Emulation and Theorem `thm:dnn-emulation` (`arxiv-2404.03761`)

Formalizes the Legendre real-root factorization and Theorem `thm:dnn-emulation` (Section 7.4,
steps (iii)–(iv)) of Ben Adcock, Simone Brugiapaglia, Nick Dexter, and Sebastian Moraga,
*Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks*
(`arXiv:2404.03761v1`), building on `Papers.arxiv-2404.03761.TanhBasics`.

## Main declarations

- **Legendre real-root factorization (Section 7.4, step (iii), `\label{Psi-nu-product}`)**:
  `exists_roots_legendre`, `legendreMulti_eq_prod_linearFactors`.
- **Theorem `thm:dnn-emulation` and downstream interfaces**:
  `exists_tanh_dnn_emulate_legendre`,
  `exists_tanh_dnn_emulate_legendre_single`,
  `exists_tanh_dnn_emulate_legendre_linearComb`.

## Source correspondence

- `adcock-smooth-high-dim-arXiv.tex` (`arXiv:2404.03761v1`,
  Section 7.4): `\label{Psi-nu-product}`, `\label{thm:dnn-emulation}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_03761

open NeuralNetwork
open scoped BigOperators

/-! ### 1. Real Root Factorization of Legendre Polynomials (Section 7.4, step (iii)) -/

section LegendreRoots

private lemma prod_X_sub_C_dvd_of_roots {R : Type*} [CommRing R] [IsDomain R] (P : Polynomial R) :
    ∀ (s : Finset R), (∀ r ∈ s, P.eval r = 0) →
      (∏ r ∈ s, (Polynomial.X - Polynomial.C r)) ∣ P := by
  classical
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨G, hG⟩ := ih fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)
    have ha0 : P.eval a = 0 := hs a (Finset.mem_insert_self a s)
    rw [hG, Polynomial.eval_mul, Polynomial.eval_prod] at ha0
    have hprod_ne : ∏ r ∈ s, (Polynomial.X - Polynomial.C r).eval a ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro r hr
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr fun h ↦ ha (h ▸ hr)
    obtain ⟨H, hH⟩ := Polynomial.dvd_iff_isRoot.mpr ((mul_eq_zero.mp ha0).resolve_left hprod_ne)
    exact ⟨H, by rw [Finset.prod_insert ha, hG, hH]; ring⟩

private lemma rodrigues_rolle_step (k : ℕ) :
    ∀ j : ℕ, j ≤ k →
      ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ (k - j)) ∣
          Polynomial.derivative^[j] ((Polynomial.X ^ 2 - 1) ^ k) ∧
      ∃ r : Fin j → ℝ, StrictMono r ∧ (∀ t, r t ∈ Set.Ioo (-1 : ℝ) 1) ∧
        ∀ t, (Polynomial.derivative^[j] ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ k)).eval (r t) = 0
  | 0, _ => ⟨dvd_rfl, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | j + 1, hj => by
    obtain ⟨⟨H, hH⟩, r, hr_mono, hr_Ioo, hr_root⟩ := rodrigues_rolle_step k j (by omega)
    set Q : Polynomial ℝ := (Polynomial.X ^ 2 - 1) ^ k
    set Pj : Polynomial ℝ := Polynomial.derivative^[j] Q
    have hk_sub : k - j = (k - (j + 1)) + 1 := by omega
    have hdvd : ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ (k - (j + 1))) ∣
        Polynomial.derivative^[j + 1] Q := by
      rw [Function.iterate_succ_apply']
      rcases eq_or_ne (k - (j + 1)) 0 with h0 | hne
      · simp [h0]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
        rw [hm]
        have hPj' : Pj = (Polynomial.X ^ 2 - 1) ^ (m + 1) * ((Polynomial.X ^ 2 - 1) * H) := by
          rw [hH, hk_sub, hm, pow_succ]; ring
        change ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ (m + 1)) ∣ Polynomial.derivative Pj
        rw [hPj', Polynomial.derivative_mul, Polynomial.derivative_pow, Nat.add_sub_cancel]
        refine dvd_add ?_ (dvd_mul_right _ _)
        rw [pow_succ']
        exact ⟨Polynomial.C ((m + 1 : ℕ) : ℝ) * Polynomial.derivative (Polynomial.X ^ 2 - 1) * H,
          by simp only [Nat.cast_add, Nat.cast_one]; ring⟩
    have hPj_m1 : Pj.eval (-1) = 0 := by rw [hH, hk_sub, pow_succ]; simp
    have hPj_p1 : Pj.eval 1 = 0 := by rw [hH, hk_sub, pow_succ]; simp
    let pts : Fin (j + 2) → ℝ := fun i ↦
      if h0 : i.val = 0 then -1
      else if hlast : i.val = j + 1 then 1
      else r ⟨i.val - 1, by omega⟩
    have hpts_mono : StrictMono pts := by
      intro a b hab
      have ha_lt : a.val < b.val := hab
      dsimp only [pts]
      by_cases ha0 : a.val = 0
      · by_cases hbl : b.val = j + 1
        · simp only [ha0, hbl, ↓reduceDIte]; norm_num
        · simp only [ha0, hbl, show b.val ≠ 0 by omega, ↓reduceDIte]
          exact (hr_Ioo ⟨b.val - 1, by omega⟩).1
      · have hal : a.val ≠ j + 1 := by omega
        by_cases hbl : b.val = j + 1
        · simp only [ha0, hal, hbl, ↓reduceDIte]; exact (hr_Ioo ⟨a.val - 1, by omega⟩).2
        · simp only [ha0, hal, hbl, show b.val ≠ 0 by omega, ↓reduceDIte]
          exact hr_mono (show (⟨a.val - 1, by omega⟩ : Fin j) < ⟨b.val - 1, by omega⟩ by
            simp [Fin.lt_def]; omega)
    have hpts_root : ∀ i : Fin (j + 2), Pj.eval (pts i) = 0 := fun i ↦ by
      dsimp only [pts]; split_ifs with h0 hlast
      · exact hPj_m1
      · exact hPj_p1
      · exact hr_root ⟨i.val - 1, by omega⟩
    have hrolle : ∀ t : Fin (j + 1),
        ∃ c ∈ Set.Ioo (pts t.castSucc) (pts t.succ), (Polynomial.derivative Pj).eval c = 0 :=
      fun t ↦ exists_hasDerivAt_eq_zero (hpts_mono (Fin.castSucc_lt_succ (i := t)))
        Pj.continuous.continuousOn
        ((hpts_root t.castSucc).trans (hpts_root t.succ).symm) (fun x _ ↦ Pj.hasDerivAt x)
    choose c hc_Ioo hc_root using hrolle
    refine ⟨hdvd, c, fun a b hab ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · have hmid : pts a.succ ≤ pts b.castSucc :=
        hpts_mono.monotone (show a.succ ≤ b.castSucc by simp [Fin.le_def]; omega)
      exact (hc_Ioo a).2.trans_le (hmid.trans (hc_Ioo b).1.le)
    · have h0 : -1 ≤ pts t.castSucc := by
        simpa [pts] using hpts_mono.monotone (Fin.zero_le t.castSucc)
      have h1 : pts t.succ ≤ 1 := by
        simpa [pts] using hpts_mono.monotone (Fin.le_last t.succ)
      exact ⟨h0.trans_lt (hc_Ioo t).1, (hc_Ioo t).2.trans_le h1⟩
    · rw [Function.iterate_succ_apply']; exact hc_root t

/-- **Real root factorization of classical Legendre polynomials**: for every `k : ℕ`, there
exist `k` roots `r : Fin k → ℝ` in `(-1, 1)` such that
`P_k(X) = leadingCoeff(P_k) * ∏ j, (X - r_j)`. -/
theorem exists_roots_legendre (k : ℕ) :
    ∃ r : Fin k → ℝ, (∀ j, r j ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (PaperLib.Polynomial.legendre k).map (algebraMap ℚ ℝ) =
        Polynomial.C ((PaperLib.Polynomial.legendre k).leadingCoeff : ℝ) *
          ∏ j : Fin k, (Polynomial.X - Polynomial.C (r j)) := by
  classical
  obtain ⟨_, r, hr_mono, hr_Ioo, hr_root⟩ := rodrigues_rolle_step k k le_rfl
  let P : Polynomial ℝ := (PaperLib.Polynomial.legendre k).map (algebraMap ℚ ℝ)
  have hrod : Polynomial.C ((2 : ℝ) ^ k * (k.factorial : ℝ)) * P =
      Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ k) := by
    have hq := congrArg (Polynomial.map (algebraMap ℚ ℝ))
      (PaperLib.Polynomial.rodrigues_legendre k)
    rw [Polynomial.map_mul, Polynomial.map_C, ← Polynomial.iterate_derivative_map,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one] at hq
    simpa only [P, map_mul, map_pow, map_ofNat, map_natCast] using hq
  have hconst_ne : (2 : ℝ) ^ k * (k.factorial : ℝ) ≠ 0 := by positivity
  have hP_roots : ∀ j : Fin k, P.eval (r j) = 0 := fun j ↦ by
    have hev := congrArg (Polynomial.eval (r j)) hrod
    rw [hr_root j, Polynomial.eval_mul, Polynomial.eval_C] at hev
    exact (mul_eq_zero.mp hev).resolve_left hconst_ne
  let s : Finset ℝ := Finset.univ.image r
  have hprod_eq : ∏ x ∈ s, (Polynomial.X - Polynomial.C x) =
      ∏ j : Fin k, (Polynomial.X - Polynomial.C (r j)) :=
    Finset.prod_image fun a _ b _ hab ↦ hr_mono.injective hab
  have hdvd : (∏ j : Fin k, (Polynomial.X - Polynomial.C (r j))) ∣ P := by
    rw [← hprod_eq]
    exact prod_X_sub_C_dvd_of_roots P s fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hP_roots j
  obtain ⟨H, hH⟩ := hdvd
  let R : Polynomial ℝ := ∏ j : Fin k, (Polynomial.X - Polynomial.C (r j))
  have hR_monic : R.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have h1 := PaperLib.Polynomial.aeval_one_legendre (R := ℝ) k
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h1
    change P.eval 1 = 1 at h1; rw [h0, Polynomial.eval_zero] at h1; exact zero_ne_one h1
  have hH_ne : H ≠ 0 := fun h0 ↦ hP_ne (by rw [hH, h0, mul_zero])
  have hP_deg : P.natDegree = k := PaperLib.Polynomial.natDegree_map_legendre k
  have hR_deg : R.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
  have hdeg_sum : P.natDegree = R.natDegree + H.natDegree := by
    rw [hH, Polynomial.natDegree_mul hR_monic.ne_zero hH_ne]
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (by omega : H.natDegree = 0)
  have hlc_P : P.leadingCoeff = ((PaperLib.Polynomial.legendre k).leadingCoeff : ℝ) := by simp [P]
  have hc_eq : c = ((PaperLib.Polynomial.legendre k).leadingCoeff : ℝ) := by
    have hlc := congrArg Polynomial.leadingCoeff hH
    rw [← hc] at hlc
    change P.leadingCoeff = (R * Polynomial.C c).leadingCoeff at hlc
    rw [hlc_P, Polynomial.leadingCoeff_mul, hR_monic.leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C] at hlc
    exact hlc.symm
  refine ⟨r, hr_Ioo, ?_⟩
  dsimp only [P] at hH; rw [hH, ← hc, hc_eq, mul_comm]

/-- Product factorization of the multivariate Legendre polynomial `Ψ_ν`
(eq. `\label{Psi-nu-product}`): for `ν.support ⊆ Θ` and `d = ∑ i, ν_i`,
`Ψ_ν(y) = c * ∏_{t < d} (T_Θ(y)_{idx(t)} - r_t)` with `c ≠ 0` and `r_t ∈ (-1, 1)`. -/
theorem legendreMulti_eq_prod_linearFactors (ν : ℕ →₀ ℕ) (Θ : Finset ℕ) (hsupp : ν.support ⊆ Θ) :
    let d : ℕ := ν.sum fun _ k ↦ k
    ∃ (c : ℝ) (idx : Fin d → Fin Θ.card) (r : Fin d → ℝ),
      c ≠ 0 ∧ (∀ t, r t ∈ Set.Ioo (-1 : ℝ) 1) ∧
      ∀ y : ℕ → ℝ,
        legendreMulti ν y = c * ∏ t : Fin d, (variableRestriction Θ y (idx t) - r t) := by
  classical
  dsimp only
  set d : ℕ := ν.sum fun _ k ↦ k
  choose r_i hr_Ioo hr_fac using fun i : ν.support ↦ exists_roots_legendre (ν i.1)
  have hcard : Fintype.card (Σ i : ν.support, Fin (ν i.1)) = d := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort ν.support (fun i ↦ ν i)
  let e : (Σ i : ν.support, Fin (ν i.1)) ≃ Fin d := Fintype.equivFinOfCardEq hcard
  let c : ℝ := ∏ i : ν.support,
    (Real.sqrt (2 * (ν i.1 : ℝ) + 1) *
      ((PaperLib.Polynomial.legendre (ν i.1)).leadingCoeff : ℝ))
  let idx : Fin d → Fin Θ.card := fun t ↦ restrictIndex Θ (hsupp (e.symm t).1.2)
  let r : Fin d → ℝ := fun t ↦ r_i (e.symm t).1 (e.symm t).2
  have hc_ne : c ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro i _
    exact mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
      (by exact_mod_cast (PaperLib.Polynomial.leadingCoeff_legendre_pos (ν i.1)).ne')
  refine ⟨c, idx, r, hc_ne, fun t ↦ hr_Ioo _ _, fun y ↦ ?_⟩
  have h1d : ∀ i : ν.support, legendre1D (ν i.1) (y i.1) =
      (Real.sqrt (2 * (ν i.1 : ℝ) + 1) *
        ((PaperLib.Polynomial.legendre (ν i.1)).leadingCoeff : ℝ)) *
        ∏ j : Fin (ν i.1), (y i.1 - r_i i j) := fun i ↦ by
    rw [legendre1D_eq_sqrt_mul_eval_map, hr_fac i]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X]; ring
  rw [legendreMulti_def, ← Finset.prod_coe_sort ν.support (fun i ↦ legendre1D (ν i) (y i))]
  simp_rw [h1d]; rw [Finset.prod_mul_distrib]
  congr 1
  have hsig : (∏ p : (Σ i : ν.support, Fin (ν i.1)), (y p.1.1 - r_i p.1 p.2)) =
      ∏ i : ν.support, ∏ j : Fin (ν i.1), (y i.1 - r_i i j) :=
    Fintype.prod_sigma (fun p : (Σ i : ν.support, Fin (ν i.1)) ↦ y p.1.1 - r_i p.1 p.2)
  have heq : (∏ p : (Σ i : ν.support, Fin (ν i.1)), (y p.1.1 - r_i p.1 p.2)) =
      ∏ t : Fin d, (variableRestriction Θ y (idx t) - r t) :=
    (Fintype.prod_equiv e.symm (fun t ↦ variableRestriction Θ y (idx t) - r t)
      (fun p ↦ y p.1.1 - r_i p.1 p.2)
      (fun t ↦ by simp only [idx, r, variableRestriction_restrictIndex])).symm
  exact hsig.symm.trans heq

end LegendreRoots

/-! ### 2. Theorem `thm:dnn-emulation` (`exists_tanh_dnn_emulate_legendre`) -/

section EmulationTheorem

private lemma deg1_le_one_cases (ν : ℕ →₀ ℕ) (hle : (ν.sum fun _ k ↦ k) ≤ 1) :
    ν = 0 ∨ ∃ i₀ ∈ ν.support, ν = Finsupp.single i₀ 1 := by
  by_cases h0 : ν = 0
  · exact Or.inl h0
  · right
    obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr h0
    have hge1 : 1 ≤ ν i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)
    have hsingle_le : ν i₀ ≤ ν.sum (fun _ k ↦ k) :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₀
    have hνi₀ : ν i₀ = 1 := by omega
    refine ⟨i₀, hi₀, ?_⟩
    ext i
    by_cases hi : i = i₀
    · subst hi; simp [hνi₀]
    · have hnotin : i ∉ ν.support := fun hmem ↦ by
        have hge1' : 1 ≤ ν i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
        have hle' := Finset.single_le_sum (f := fun j ↦ ν j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hi, hmem⟩)
        have hadd : ν i₀ + ∑ j ∈ ν.support.erase i₀, ν j = ν.sum (fun _ k ↦ k) :=
          Finset.add_sum_erase ν.support (fun j ↦ ν j) hi₀
        omega
      simp [Finsupp.notMem_support_iff.mp hnotin, Ne.symm hi]

private lemma emulate_single_deg_zero {Θ : Finset ℕ} {k : ℕ} (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Φ : ANN) (hin : Φ.inDim = Θ.card) (hout : Φ.outDim = 1),
      Φ.length = k + 1 ∧ dnnWidth Φ ≤ 1 ∧
      ∀ z : Fin Θ.card → ℝ, |1 - Φ.realizeAt Real.tanh hin hout z 0| ≤ δ := by
  let Φ₀ := ANN.affineANN (0 : Matrix (Fin 1) (Fin Θ.card) ℝ) (fun _ ↦ (1 : ℝ))
  have hout₀ : Φ₀.outDim = 1 := rfl
  refine ⟨tanhPadANN Φ₀ hout₀ k 1 δ, inDim_tanhPadANN Φ₀ hout₀ k 1 δ,
    outDim_tanhPadANN Φ₀ hout₀ k 1 δ,
    by rw [length_tanhPadANN, ANN.length_affineANN]; omega,
    (dnnWidth_tanhPadANN_le Φ₀ hout₀ k 1 δ).trans (by simp [Φ₀]), fun z ↦ ?_⟩
  have hΦ₀ : Φ₀.realize Real.tanh z ((0 : Fin 1).cast hout₀.symm) = 1 := by simp [Φ₀]
  have hpad := abs_realizeAt_tanhPadANN_sub_le hout₀ k one_pos hδ (x := z) (by simp [hΦ₀])
  rw [hΦ₀] at hpad; rw [abs_sub_comm]; exact hpad

private lemma emulate_single_legendre {ν : ℕ →₀ ℕ} {Θ : Finset ℕ} (hsupp : ν.support ⊆ Θ)
    {k : ℕ} (hk : 1 ≤ k) (hdeg_le : (ν.sum fun _ m ↦ m) ≤ 2 ^ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Φ : ANN) (hin : Φ.inDim = Θ.card) (hout : Φ.outDim = 1),
      Φ.length = k + 1 ∧ dnnWidth Φ ≤ 4 * max 1 (ν.sum fun _ m ↦ m) ∧
      ∀ y : ℕ → ℝ, (∀ i, y i ∈ Set.Icc (-1 : ℝ) 1) →
        |legendreMulti ν y - Φ.realizeAt Real.tanh hin hout (variableRestriction Θ y) 0| ≤ δ := by
  set d : ℕ := ν.sum fun _ m ↦ m
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · have hν0 : ν = 0 := by
      rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hpos : 0 < ν i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hle : ν i ≤ d := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      omega
    subst hν0
    obtain ⟨Φ, hin, hout, hlen, hw, herr⟩ := emulate_single_deg_zero (Θ := Θ) (k := k) δ hδ
    exact ⟨Φ, hin, hout, hlen, hw.trans (by omega), fun y _ ↦ by simpa using herr _⟩
  · obtain ⟨c, idx, r, _, hr_Ioo, hfac⟩ := legendreMulti_eq_prod_linearFactors ν Θ hsupp
    set ε : ℝ := δ / (|c| + 1)
    have hε : 0 < ε := div_pos hδ (by positivity)
    obtain ⟨P, hinP, houtP, hlenP, hwP, herrP⟩ :=
      exists_tanh_prod k hk d hdpos hdeg_le (M := 2) (ε := ε) (by norm_num) hε
    let A : AffineLayer Θ.card d :=
      ⟨Matrix.of fun t p ↦ if p = idx t then (1 : ℝ) else 0, fun t ↦ -r t⟩
    have hcompat : (ANN.scalarMul c P).inDim = (ANN.single A).outDim := by
      rw [ANN.inDim_scalarMul, hinP, ANN.outDim_single]
    let Φ := (ANN.scalarMul c P).comp (ANN.single A) hcompat
    have hin : Φ.inDim = Θ.card := rfl
    have hout : Φ.outDim = 1 := houtP
    refine ⟨Φ, hin, hout, ?_, ?_, fun y hy ↦ ?_⟩
    · dsimp only [Φ]; rw [ANN.length_comp, ANN.length_scalarMul, hlenP, ANN.length_single]; omega
    · dsimp only [Φ]; rw [dnnWidth_comp, dnnWidth_single, Nat.max_zero, dnnWidth_scalarMul]
      exact hwP.trans (by omega)
    · have hA_eval : ∀ z : Fin Θ.card → ℝ, A.eval z = fun t ↦ z (idx t) - r t := fun z ↦ by
        ext t; simp only [A, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
        rw [Finset.sum_eq_single (idx t) (fun p _ hp ↦ by simp [hp])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [sub_eq_add_neg]
      have hA_bd : ∀ t : Fin d, |A.eval (variableRestriction Θ y) t| ≤ 2 := fun t ↦ by
        rw [hA_eval]
        have hy_bd : |variableRestriction Θ y (idx t)| ≤ 1 := by
          rw [variableRestriction_apply]; exact abs_le.mpr (hy _)
        exact (abs_sub _ _).trans (by linarith [abs_le.mpr ⟨(hr_Ioo t).1.le, (hr_Ioo t).2.le⟩])
      have hP_err := herrP (A.eval (variableRestriction Θ y)) hA_bd
      have hΦ_eval : Φ.realizeAt Real.tanh hin hout (variableRestriction Θ y) 0 =
          c * P.realizeAt Real.tanh hinP houtP (A.eval (variableRestriction Θ y)) 0 := by
        have h1 : Φ.realizeAt Real.tanh hin hout (variableRestriction Θ y) 0 =
            (ANN.scalarMul c P).realizeAt Real.tanh hinP houtP
              ((ANN.single A).realizeAt Real.tanh (ANN.inDim_single A) (ANN.outDim_single A)
                (variableRestriction Θ y)) 0 :=
          congrFun (ANN.realizeAt_comp (ANN.scalarMul c P) (ANN.single A) hcompat Real.tanh
            (ANN.inDim_single A) (ANN.outDim_single A) hinP houtP
            (variableRestriction Θ y)) 0
        have hA : (ANN.single A).realizeAt Real.tanh (ANN.inDim_single A) (ANN.outDim_single A)
            (variableRestriction Θ y) = A.eval (variableRestriction Θ y) := by
          ext t; simp
        rw [h1, hA, congrFun (ANN.realizeAt_scalarMul c P Real.tanh hinP houtP _) 0,
          Pi.smul_apply, smul_eq_mul]
      rw [hΦ_eval, hfac y]
      have hdiff : c * ∏ t : Fin d, (variableRestriction Θ y (idx t) - r t) -
            c * P.realizeAt Real.tanh hinP houtP (A.eval (variableRestriction Θ y)) 0 =
          c * (∏ t : Fin d, A.eval (variableRestriction Θ y) t -
            P.realizeAt Real.tanh hinP houtP (A.eval (variableRestriction Θ y)) 0) := by
        rw [hA_eval]; ring
      rw [hdiff, abs_mul, abs_sub_comm (∏ t : Fin d, A.eval (variableRestriction Θ y) t)]
      calc |c| * |P.realizeAt Real.tanh hinP houtP (A.eval (variableRestriction Θ y)) 0 -
              ∏ t : Fin d, A.eval (variableRestriction Θ y) t|
          ≤ |c| * ε := mul_le_mul_of_nonneg_left hP_err (abs_nonneg c)
        _ ≤ (|c| + 1) * (δ / (|c| + 1)) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le
        _ = δ := by field_simp [(by positivity : |c| + 1 ≠ 0)]

/-- **Theorem `thm:dnn-emulation` (Emulating multivariate Legendre polynomials with tanh DNNs)**:
Given a finite multi-index set `Λ` with `supp(ν) ⊆ Θ` for all `ν ∈ Λ`, an enumeration
`e : Fin Λ.card ≃ Λ`, and accuracy `0 < δ`, there exists a tanh DNN `Φ` with `Φ.inDim = Θ.card`
and `Φ.outDim = Λ.card` approximating `(Ψ_ν ∘ T_Θ)_{ν ∈ Λ}` uniformly to within `δ` on `[-1, 1]^ℕ`,
with `dnnWidth Φ ≤ 4 * |Λ| * m(Λ)` and `dnnDepth Φ ≤ 2 * log₂(m(Λ))`, where
`m(Λ) = sup_{ν ∈ Λ} ‖ν‖₁`. -/
theorem exists_tanh_dnn_emulate_legendre
    (Λ : Finset (ℕ →₀ ℕ)) (Θ : Finset ℕ) (hsupp : ∀ ν ∈ Λ, ν.support ⊆ Θ)
    (e : Fin Λ.card ≃ Λ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Φ : ANN) (hin : Φ.inDim = Θ.card) (hout : Φ.outDim = Λ.card),
      (∀ (j : Fin Λ.card) (y : ℕ → ℝ), (∀ i, y i ∈ Set.Icc (-1 : ℝ) 1) →
        |legendreMulti (e j).1 y - Φ.realizeAt Real.tanh hin hout (variableRestriction Θ y) j| ≤
          δ) ∧
      (dnnWidth Φ : ℝ) ≤
        4 * (Λ.card : ℝ) * ((Λ.sup (fun ν ↦ ν.sum fun _ k ↦ k) : ℕ) : ℝ) ∧
      (dnnDepth Φ : ℝ) ≤ 2 * Real.logb 2 ((Λ.sup (fun ν ↦ ν.sum fun _ k ↦ k) : ℕ) : ℝ) := by
  classical
  set mΛ : ℕ := Λ.sup (fun ν ↦ ν.sum fun _ k ↦ k)
  by_cases hm : mΛ ≤ 1
  · let rowWeight : Fin Λ.card → Fin Θ.card → ℝ := fun j p ↦
      if (e j).1 = 0 then 0
      else if hne : (e j).1.support.Nonempty then
        if p = restrictIndex Θ (hsupp (e j).1 (e j).2 hne.choose_spec) then Real.sqrt 3 else 0
      else 0
    let rowBias : Fin Λ.card → ℝ := fun j ↦ if (e j).1 = 0 then 1 else 0
    let Φ := ANN.affineANN (Matrix.of rowWeight) rowBias
    have hin : Φ.inDim = Θ.card := rfl
    have hout : Φ.outDim = Λ.card := rfl
    refine ⟨Φ, hin, hout, fun j y _ ↦ ?_, ?_, ?_⟩
    · have hdeg : ((e j).1.sum fun _ k ↦ k) ≤ 1 :=
        (Finset.le_sup (f := fun ν : ℕ →₀ ℕ ↦ ν.sum fun _ k ↦ k) (e j).2).trans hm
      have hreal : Φ.realizeAt Real.tanh hin hout (variableRestriction Θ y) j =
          (∑ p : Fin Θ.card, rowWeight j p * variableRestriction Θ y p) + rowBias j := by
        simp [Φ, ANN.realizeAt_apply, Matrix.mulVec, dotProduct]
      rw [hreal]
      rcases deg1_le_one_cases (e j).1 hdeg with h0 | ⟨i₀, hi₀, hsingle⟩
      · have hsum0 : ∑ p : Fin Θ.card, rowWeight j p * variableRestriction Θ y p = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by simp [rowWeight, h0]
        rw [hsum0, zero_add]; simp [rowBias, h0, hδ.le]
      · have hne_zero : (e j).1 ≠ 0 := by
          intro heq; rw [heq] at hsingle
          have h1 := DFunLike.congr_fun hsingle i₀; simp at h1
        have hsupp_eq : (e j).1.support = {i₀} := by
          rw [hsingle, Finsupp.support_single]; simp
        have hsupp_ne : (e j).1.support.Nonempty := ⟨i₀, hi₀⟩
        have hchoose : hsupp_ne.choose = i₀ := by simpa [hsupp_eq] using hsupp_ne.choose_spec
        let p₀ := restrictIndex Θ (hsupp (e j).1 (e j).2 hsupp_ne.choose_spec)
        have hsum_val : ∑ p : Fin Θ.card, rowWeight j p * variableRestriction Θ y p =
            Real.sqrt 3 * y i₀ := by
          rw [Finset.sum_eq_single p₀]
          · have hrw : rowWeight j p₀ = Real.sqrt 3 := by
              dsimp only [rowWeight]; simp [hne_zero, hsupp_ne, p₀]
            rw [hrw, variableRestriction_restrictIndex, hchoose]
          · intro p _ hp
            have hrw : rowWeight j p = 0 := by
              dsimp only [rowWeight, p₀] at hp ⊢; simp [hne_zero, hsupp_ne, hp]
            rw [hrw, zero_mul]
          · intro hp; exact absurd (Finset.mem_univ _) hp
        have hbias0 : rowBias j = 0 := by simp [rowBias, hne_zero]
        rw [hsum_val, hbias0, add_zero, hsingle, legendreMulti_single, legendre1D_one, sub_self,
          abs_zero]
        exact hδ.le
    · simp only [Φ, dnnWidth_affineANN, Nat.cast_zero]; positivity
    · simp only [Φ, dnnDepth_affineANN, Nat.cast_zero]
      rcases (by omega : mΛ = 0 ∨ mΛ = 1) with hm0 | hm1
      · simp [hm0]
      · simp [hm1]
  · push Not at hm
    set k : ℕ := Nat.clog 2 mΛ
    have hk_pos : 1 ≤ k := Nat.clog_pos (by decide) hm
    have hm_le_pow : mΛ ≤ 2 ^ k := Nat.le_pow_clog (by decide) mΛ
    have hpow_pred_lt : 2 ^ (k - 1) < mΛ := Nat.pow_pred_clog_lt_self 2 hm
    have hbranch : ∀ j : Fin Λ.card,
        ∃ (Φj : ANN) (hin : Φj.inDim = Θ.card) (hout : Φj.outDim = 1),
          Φj.length = k + 1 ∧ dnnWidth Φj ≤ 4 * mΛ ∧
      ∀ y : ℕ → ℝ, (∀ i, y i ∈ Set.Icc (-1 : ℝ) 1) →
        |legendreMulti (e j).1 y - Φj.realizeAt Real.tanh hin hout (variableRestriction Θ y) 0| ≤
          δ := fun j ↦ by
      have hdeg_le_m : ((e j).1.sum fun _ m ↦ m) ≤ mΛ :=
        Finset.le_sup (f := fun ν : ℕ →₀ ℕ ↦ ν.sum fun _ m ↦ m) (e j).2
      obtain ⟨Φj, hinj, houtj, hlenj, hwj, herrj⟩ :=
        emulate_single_legendre (hsupp (e j).1 (e j).2) hk_pos (hdeg_le_m.trans hm_le_pow) hδ
      exact ⟨Φj, hinj, houtj, hlenj, hwj.trans (by omega), herrj⟩
    choose Φj hinj houtj hlenj hwj herrj using hbranch
    let par := ANN.parallelizeConstInOut (k + 1) Θ.card 1 Φj hlenj hinj houtj
    let extNet := ANN.extensionANN Θ.card Λ.card
    let readMat : Matrix (Fin Λ.card) (Fin (Λ.card * 1)) ℝ :=
      Matrix.of fun j idx ↦ if idx = finProdFinEquiv (j, 0) then 1 else 0
    have hcompat1 : (ANN.matrixANN readMat).inDim = par.outDim := by
      rw [ANN.inDim_matrixANN, ANN.outDim_parallelizeConstInOut]
    have hcompat2 : ((ANN.matrixANN readMat).comp par hcompat1).inDim = extNet.outDim := by
      rw [ANN.inDim_comp, ANN.inDim_parallelizeConstInOut, ANN.outDim_extensionANN]
    let Φ := ((ANN.matrixANN readMat).comp par hcompat1).comp extNet hcompat2
    have hin : Φ.inDim = Θ.card := rfl
    have hout : Φ.outDim = Λ.card := rfl
    refine ⟨Φ, hin, hout, fun j y hy ↦ ?_, ?_, ?_⟩
    · have hΦ_eval : Φ.realizeAt Real.tanh hin hout (variableRestriction Θ y) j =
          (Φj j).realizeAt Real.tanh (hinj j) (houtj j) (variableRestriction Θ y) 0 := by
        have hcomp1 : ((ANN.matrixANN readMat).comp par hcompat1).inDim = Λ.card * Θ.card := by
          rw [ANN.inDim_comp, ANN.inDim_parallelizeConstInOut]
        have h1 : Φ.realizeAt Real.tanh hin hout (variableRestriction Θ y) j =
            ((ANN.matrixANN readMat).comp par hcompat1).realizeAt Real.tanh hcomp1
              (ANN.outDim_matrixANN readMat)
              (extNet.realizeAt Real.tanh (ANN.inDim_extensionANN Θ.card Λ.card)
                (ANN.outDim_extensionANN Θ.card Λ.card) (variableRestriction Θ y)) j :=
          congrFun (ANN.realizeAt_comp ((ANN.matrixANN readMat).comp par hcompat1) extNet hcompat2
            Real.tanh (ANN.inDim_extensionANN Θ.card Λ.card)
            (ANN.outDim_extensionANN Θ.card Λ.card) hcomp1
            (ANN.outDim_matrixANN readMat) (variableRestriction Θ y)) j
        have hext : extNet.realizeAt Real.tanh (ANN.inDim_extensionANN Θ.card Λ.card)
            (ANN.outDim_extensionANN Θ.card Λ.card) (variableRestriction Θ y) =
            concatVec (fun _ : Fin Λ.card ↦ variableRestriction Θ y) := by
          ext idx; simp [extNet, ANN.realizeAt_apply, ANN.realize_extensionANN]
        have hin_par : par.inDim = Λ.card * Θ.card := ANN.inDim_parallelizeConstInOut _ _ _ _ _ _ _
        have hout_par : par.outDim = Λ.card * 1 := ANN.outDim_parallelizeConstInOut _ _ _ _ _ _ _
        have h_mid : ((ANN.matrixANN readMat).comp par hcompat1).realizeAt Real.tanh hcomp1
              (ANN.outDim_matrixANN readMat)
              (concatVec fun _ : Fin Λ.card ↦ variableRestriction Θ y) j =
            (ANN.matrixANN readMat).realizeAt Real.tanh (ANN.inDim_matrixANN readMat)
              (ANN.outDim_matrixANN readMat)
              (par.realizeAt Real.tanh hin_par hout_par
                (concatVec fun _ : Fin Λ.card ↦ variableRestriction Θ y)) j :=
          congrFun (ANN.realizeAt_comp (ANN.matrixANN readMat) par hcompat1 Real.tanh
            hin_par hout_par (ANN.inDim_matrixANN readMat) (ANN.outDim_matrixANN readMat)
            (concatVec fun _ : Fin Λ.card ↦ variableRestriction Θ y)) j
        have hpar : par.realizeAt Real.tanh hin_par hout_par
              (concatVec fun _ : Fin Λ.card ↦ variableRestriction Θ y) =
            concatVec (fun i : Fin Λ.card ↦
              (Φj i).realizeAt Real.tanh (hinj i) (houtj i) (variableRestriction Θ y)) := by
          ext idx
          rw [ANN.realizeAt_apply]
          have hcast_in : castVec hin_par
              (concatVec fun _ : Fin Λ.card ↦ variableRestriction Θ y) =
              concatVec fun _ : Fin Λ.card ↦ variableRestriction Θ y :=
            funext fun t ↦ congrArg (concatVec fun _ : Fin Λ.card ↦ variableRestriction Θ y)
              (Fin.ext rfl)
          have hcast_out : Fin.cast hout_par.symm idx = idx := Fin.ext rfl
          dsimp only [par] at hcast_in ⊢
          rw [hcast_in, hcast_out, ANN.realize_parallelizeConstInOut]
        have hmat : ∀ v : Fin (Λ.card * 1) → ℝ,
            (ANN.matrixANN readMat).realizeAt Real.tanh (ANN.inDim_matrixANN readMat)
              (ANN.outDim_matrixANN readMat) v j = v (finProdFinEquiv (j, 0)) := fun v ↦ by
          have hm : (ANN.matrixANN readMat).realizeAt Real.tanh (ANN.inDim_matrixANN readMat)
              (ANN.outDim_matrixANN readMat) v j = readMat.mulVec v j := by simp
          rw [hm]; simp only [Matrix.mulVec, dotProduct, readMat, Matrix.of_apply]
          rw [Finset.sum_eq_single (finProdFinEquiv (j, 0))
            (fun idx _ hne ↦ by simp [hne]) (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
          simp
        rw [h1, hext, h_mid, hpar, hmat, concatVec_apply]
      rw [hΦ_eval]; exact herrj j y hy
    · have hw_nat : dnnWidth Φ ≤ 4 * Λ.card * mΛ := by
        dsimp only [Φ]
        rw [dnnWidth_comp, dnnWidth_extensionANN, Nat.max_zero, dnnWidth_comp,
          dnnWidth_matrixANN, Nat.zero_max]
        calc dnnWidth par ≤ ∑ j : Fin Λ.card, dnnWidth (Φj j) :=
              dnnWidth_parallelizeConstInOut_le Θ.card 1 Φj hlenj hinj houtj (by omega)
          _ ≤ ∑ _j : Fin Λ.card, 4 * mΛ := Finset.sum_le_sum fun j _ ↦ hwj j
          _ = 4 * Λ.card * mΛ := by simp; ring
      exact_mod_cast hw_nat
    · have hd_nat : dnnDepth Φ = k - 1 := by
        dsimp only [Φ, extNet]
        rw [dnnDepth_comp_extensionANN, dnnDepth_comp_matrixANN,
          dnnDepth_parallelizeConstInOut _ _ _ _ _ _ (by omega)]
        omega
      rw [hd_nat]
      have hpow_real : ((2 : ℝ) ^ (k - 1)) < (mΛ : ℝ) := by exact_mod_cast hpow_pred_lt
      have hlog_lt : ((k - 1 : ℕ) : ℝ) < Real.logb 2 (mΛ : ℝ) := by
        rw [show ((k - 1 : ℕ) : ℝ) = Real.logb 2 ((2 : ℝ) ^ (k - 1)) by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]]
        exact Real.logb_lt_logb (by norm_num) (by positivity) hpow_real
      have hlog_nn : 0 ≤ Real.logb 2 (mΛ : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hm.le)
      linarith

/-- Single-index specialization of `exists_tanh_dnn_emulate_legendre`: emulates a single
multivariate Legendre polynomial `Ψ_ν` on `[-1, 1]^ℕ` to within `δ`. -/
theorem exists_tanh_dnn_emulate_legendre_single
    (ν : ℕ →₀ ℕ) (Θ : Finset ℕ) (hsupp : ν.support ⊆ Θ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Φ : ANN) (hin : Φ.inDim = Θ.card) (hout : Φ.outDim = 1),
      (∀ y : ℕ → ℝ, (∀ i, y i ∈ Set.Icc (-1 : ℝ) 1) →
        |legendreMulti ν y - Φ.realizeAt Real.tanh hin hout (variableRestriction Θ y) 0| ≤ δ) ∧
      (dnnWidth Φ : ℝ) ≤ 4 * ((ν.sum fun _ k ↦ k : ℕ) : ℝ) ∧
      (dnnDepth Φ : ℝ) ≤ 2 * Real.logb 2 ((ν.sum fun _ k ↦ k : ℕ) : ℝ) := by
  let e : Fin ({ν} : Finset (ℕ →₀ ℕ)).card ≃ ({ν} : Finset (ℕ →₀ ℕ)) :=
    { toFun := fun _ ↦ ⟨ν, Finset.mem_singleton_self ν⟩
      invFun := fun _ ↦ ⟨0, by simp⟩
      left_inv := fun j ↦ Fin.ext (by
        have hj : (j : ℕ) < 1 := lt_of_lt_of_eq j.isLt (Finset.card_singleton ν); simp; omega)
      right_inv := fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2).symm }
  obtain ⟨Φ, hin, hout, herr, hw, hd⟩ := exists_tanh_dnn_emulate_legendre {ν} Θ
    (fun μ hμ ↦ (Finset.mem_singleton.mp hμ) ▸ hsupp) e hδ
  have hout1 : Φ.outDim = 1 := hout.trans (Finset.card_singleton ν)
  refine ⟨Φ, hin, hout1, fun y hy ↦ ?_,
    by simpa [Finset.sup_singleton] using hw, by simpa [Finset.sup_singleton] using hd⟩
  have heq : Φ.realizeAt Real.tanh hin hout1 (variableRestriction Θ y) 0 =
      Φ.realizeAt Real.tanh hin hout (variableRestriction Θ y) ⟨0, by simp⟩ := by
    simp only [ANN.realizeAt_apply]; congr 1
  rw [heq]; simpa [e] using herr ⟨0, by simp⟩ y hy

/-- Scalar linear-combination specialization of `exists_tanh_dnn_emulate_legendre`: emulates
`y ↦ ∑_{ν ∈ Λ} c_ν Ψ_ν(y)` uniformly to within `δ` on `[-1, 1]^ℕ` using a single-output tanh DNN
`c^⊤ Φ_{Λ, δ'}` with the same width and depth bounds as `exists_tanh_dnn_emulate_legendre`. -/
theorem exists_tanh_dnn_emulate_legendre_linearComb
    (Λ : Finset (ℕ →₀ ℕ)) (Θ : Finset ℕ) (hsupp : ∀ ν ∈ Λ, ν.support ⊆ Θ)
    (c : (ℕ →₀ ℕ) → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Φ : ANN) (hin : Φ.inDim = Θ.card) (hout : Φ.outDim = 1),
      (∀ y : ℕ → ℝ, (∀ i, y i ∈ Set.Icc (-1 : ℝ) 1) →
        |(∑ ν ∈ Λ, c ν * legendreMulti ν y) -
          Φ.realizeAt Real.tanh hin hout (variableRestriction Θ y) 0| ≤ δ) ∧
      (dnnWidth Φ : ℝ) ≤
        4 * (Λ.card : ℝ) * ((Λ.sup (fun ν ↦ ν.sum fun _ k ↦ k) : ℕ) : ℝ) ∧
      (dnnDepth Φ : ℝ) ≤ 2 * Real.logb 2 ((Λ.sup (fun ν ↦ ν.sum fun _ k ↦ k) : ℕ) : ℝ) := by
  classical
  let e : Fin Λ.card ≃ Λ := Λ.equivFin.symm
  set C : ℝ := ∑ ν ∈ Λ, |c ν|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set δ' : ℝ := δ / (C + 1)
  have hδ' : 0 < δ' := div_pos hδ (by linarith)
  obtain ⟨Φ₀, hin₀, hout₀, herr₀, hw₀, hd₀⟩ :=
    exists_tanh_dnn_emulate_legendre Λ Θ hsupp e hδ'
  let Z : Matrix (Fin Λ.card) (Fin 1) ℝ := Matrix.of fun j _ ↦ c (e j).1
  let Φ := tanhLinearReadout Φ₀ hout₀ Z
  have hinΦ : Φ.inDim = Θ.card := (inDim_tanhLinearReadout Φ₀ hout₀ Z).trans hin₀
  have houtΦ : Φ.outDim = 1 := outDim_tanhLinearReadout Φ₀ hout₀ Z
  refine ⟨Φ, hinΦ, houtΦ, fun y hy ↦ ?_, by simpa [Φ] using hw₀, by simpa [Φ] using hd₀⟩
  have hread : Φ.realizeAt Real.tanh hinΦ houtΦ (variableRestriction Θ y) 0 =
      ∑ j : Fin Λ.card, c (e j).1 *
        Φ₀.realizeAt Real.tanh hin₀ hout₀ (variableRestriction Θ y) j := by
    simpa [Φ, Z] using realizeAt_tanhLinearReadout Φ₀ hin₀ hout₀ Z Real.tanh
      (variableRestriction Θ y) 0
  have hsum : ∑ ν ∈ Λ, c ν * legendreMulti ν y =
      ∑ j : Fin Λ.card, c (e j).1 * legendreMulti (e j).1 y := by
    rw [← Finset.sum_coe_sort Λ (fun ν ↦ c ν * legendreMulti ν y)]
    exact (Fintype.sum_equiv e _ (fun x : Λ ↦ c x.1 * legendreMulti x.1 y) fun _ ↦ rfl).symm
  have hsum_abs : ∑ j : Fin Λ.card, |c (e j).1| = C := by
    rw [show C = ∑ x : Λ, |c x.1| from (Finset.sum_coe_sort Λ (fun ν ↦ |c ν|)).symm]
    exact Fintype.sum_equiv e (fun j ↦ |c (e j).1|) (fun x : Λ ↦ |c x.1|) fun _ ↦ rfl
  rw [hread, hsum, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin Λ.card, (c (e j).1 * legendreMulti (e j).1 y -
          c (e j).1 * Φ₀.realizeAt Real.tanh hin₀ hout₀ (variableRestriction Θ y) j)|
      ≤ ∑ j : Fin Λ.card, |c (e j).1 * (legendreMulti (e j).1 y -
          Φ₀.realizeAt Real.tanh hin₀ hout₀ (variableRestriction Θ y) j)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun j _ ↦ by ring_nf
    _ ≤ ∑ j : Fin Λ.card, |c (e j).1| * δ' := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (herr₀ j y hy) (abs_nonneg _)
    _ = C * δ' := by rw [← Finset.sum_mul, hsum_abs]
    _ ≤ (C + 1) * (δ / (C + 1)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ'.le
    _ = δ := by field_simp [(by linarith : C + 1 ≠ 0)]

end EmulationTheorem

end Papers.arxiv_2404_03761
