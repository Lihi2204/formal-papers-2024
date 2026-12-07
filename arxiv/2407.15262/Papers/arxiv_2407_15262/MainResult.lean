module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Rocha, "A note about the discrete
   Riesz potential on $\mathbb{Z}^n$", arXiv:2407.15262v2, https://arxiv.org/abs/2407.15262v2.
   Original paper copyright (c) 2024-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.DiscreteHardySpace.AtomicDecomposition
public import PaperLib.Analysis.DiscreteHardySpace.RieszPotential

import Papers.arxiv_2407_15262.AtomEstimate
import Papers.arxiv_2407_15262.Preliminaries
import TauCeti.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Boundedness of the Discrete Riesz Potential from $H^p(\mathbb{Z}^n)$ to $\ell^q(\mathbb{Z}^n)$

Formalization of Section 1 Theorem 1.2 and Section 3 Theorems 3.1 and 3.3 of Pablo Rocha,
*A note about the discrete Riesz potential on $\mathbb{Z}^n$* (`arXiv:2407.15262v2`,
`A_note_Riesz_pot_on_Zn.tex`, lines 142–157 and 302–378):

1. **Theorem 1.2**: `discreteHardy_atomic_decomposition` exports the
   Boza–Carro atomic decomposition of $H^p(\mathbb{Z}^n)$ ($n \ge 1$, $0 < p \le 1$), proved
   unconditionally in `PaperLib` as `MeasureTheory.boza_carro_discrete_hardy_atomic_decomposition`
   (Boza and Carro, *Proc. Roy. Soc. Edinburgh Sect. A* 132(1) (2002), 25–43, Theorem 3.7).
2. **Theorem 3.1 (under standard Lean axioms)**:
   `rieszPotential_holder_pointwise_le`,
   `norm_rieszPotential_le_tsum_prod_unitRieszKernel`,
   `eLpNorm_rieszPotential_le_prod_unitRieszKernel`, and
   `discreteRieszPotential_lp_lq`.
3. **Theorem 3.3 / Intro Theorem**:
   `hasSum_discreteRieszPotential_of_atomic_decomp` and
   `enorm_discreteRieszPotential_le_tsum_atoms`,
   `eLpNorm_rieszPotential_le_tsum_of_one_le` (Eq. `(11)`, $1 \le q$),
   `eLpNorm_rieszPotential_rpow_le_tsum_of_lt_one` (Eq. `(12)`, $0 < q < 1$),
   `tsum_rpow_min_one_le_rpow`, `discreteRieszPotential_hardy_lq_bound`,
   `memLp_discreteRieszPotential_of_memDiscreteHardy`,
   `exists_nonzero_dipole_rieszPotential_hardy_bound`, and
   `single_pointMass_l1_not_rieszPotential_lq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_15262

open MeasureTheory Filter Finset Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Atomic Decomposition of $H^p(\mathbb{Z}^n)$ -/

/-- Atomic decomposition of $H^p(\mathbb{Z}^n)$ ($n \ge 1$, $0 < p \le 1$): every
$b \in H^p(\mathbb{Z}^n)$ can be written as $b = \sum_{k=0}^\infty \lambda_k a_k$ converging in
$H^p(\mathbb{Z}^n)$, where each $a_k$ is a $(p, \infty, d_p)$-atom and
$\sum_k |\lambda_k|^p \le C \|b\|_{H^p(\mathbb{Z}^n)}^p$. -/
theorem discreteHardy_atomic_decomposition {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    ∃ C > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ, MemDiscreteHardy p b →
      ∃ (k₀ : ℕ → Fin n → ℤ) (m : ℕ → ℕ) (a : ℕ → (Fin n → ℤ) → ℂ) (lam : ℕ → ℂ),
        (∀ k : ℕ, IsDiscreteAtom p (k₀ k) (m k) (a k)) ∧
        (∑' k : ℕ, ‖lam k‖ₑ ^ p) ≤ ENNReal.ofReal C * discreteHardyEQuasinorm p b ^ p ∧
        Filter.Tendsto
          (fun N : ℕ ↦ discreteHardyEQuasinorm p (b - ∑ k ∈ Finset.range N, lam k • a k))
          Filter.atTop (𝓝 0) :=
  boza_carro_discrete_hardy_atomic_decomposition hn hp₀ hp₁

/-! ### 2. $\ell^p(\mathbb{Z}^n) \to \ell^q(\mathbb{Z}^n)$ Boundedness of $I_\alpha$ -/

private lemma holderConjugate_div_sub_one {p : ℝ} (hp₁ : 1 < p) :
    p.HolderConjugate (p / (p - 1)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp₁
  have hpsub : 0 < p - 1 := sub_pos.mpr hp₁
  refine Real.holderConjugate_iff.mpr ⟨hp₁, ?_⟩; field_simp [hp_pos.ne', hpsub.ne']; ring

private lemma sobolev_rpow_pos {n : ℕ} {α p q : ℝ} (hα₀ : 0 < α) (hαn : α < (n : ℝ))
    (hp₀ : 0 < p) (hpα : p < (n : ℝ) / α) (hpq : q⁻¹ = p⁻¹ - α / (n : ℝ)) : 0 < q := by
  refine inv_pos.mp ?_; rw [hpq, sub_pos, inv_eq_one_div, div_lt_div_iff₀ (hα₀.trans hαn) hp₀]
  linarith [(lt_div_iff₀ hα₀).mp hpα]

/-- Pointwise Hölder estimate and absolute summability for the discrete Riesz potential
$I_\alpha b$: for $0 < \alpha < n$, $1 < p < n / \alpha$, and $b \in \ell^p(\mathbb{Z}^n)$, the
kernel $k \mapsto |k|^{\alpha - n}$ lies in $\ell^{p'}(\mathbb{Z}^n \setminus \{0\})$,
$I_\alpha b(j)$ converges absolutely at every $j \in \mathbb{Z}^n$, and
$|(I_\alpha b)(j)| \le \|b\|_{\ell^p(\mathbb{Z}^n)}
  \|| \cdot |^{\alpha - n}\|_{\ell^{p'}(\mathbb{Z}^n \setminus \{0\})}$. -/
theorem rieszPotential_holder_pointwise_le {n : ℕ} {α p : ℝ}
    (hα₀ : 0 < α) (hαn : α < (n : ℝ)) (hp₁ : 1 < p) (hpα : p < (n : ℝ) / α)
    {b : (Fin n → ℤ) → ℂ} (hb : eLpNorm b (ENNReal.ofReal p) Measure.count < ⊤)
    (j : Fin n → ℤ) :
    Summable (fun i : {i : Fin n → ℤ // i ≠ j} ↦
      ‖b i.1‖ / latticeNorm (i.1 - j) ^ ((n : ℝ) - α)) ∧
    discreteRieszPotentialENorm α b j < ⊤ ∧
    eLpNorm (fun k : Fin n → ℤ ↦ if k = 0 then (0 : ℝ) else latticeNorm k ^ (α - (n : ℝ)))
      (ENNReal.ofReal (p / (p - 1))) Measure.count < ⊤ ∧
    ‖discreteRieszPotential α b j‖ₑ ≤
      eLpNorm b (ENNReal.ofReal p) Measure.count *
        eLpNorm (fun k : Fin n → ℤ ↦ if k = 0 then (0 : ℝ) else latticeNorm k ^ (α - (n : ℝ)))
          (ENNReal.ofReal (p / (p - 1))) Measure.count := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := hα₀.trans hαn
  have hp_pos : 0 < p := zero_lt_one.trans hp₁
  set p' : ℝ := p / (p - 1)
  have hconj : p.HolderConjugate p' := holderConjugate_div_sub_one hp₁
  have hp'_pos : 0 < p' := hconj.symm.pos
  have hαn_inv : α / (n : ℝ) < p⁻¹ := by
    rw [inv_eq_one_div, div_lt_div_iff₀ hn_pos hp_pos]; linarith [(lt_div_iff₀ hα₀).mp hpα]
  have hp'_inv : p'⁻¹ < ((n : ℝ) - α) / (n : ℝ) := by
    rw [sub_div, div_self hn_pos.ne']; linarith [hconj.inv_add_inv_eq_one]
  have hp'_gt : (n : ℝ) / ((n : ℝ) - α) < p' := by
    have hlt := (inv_lt_inv₀ (div_pos (sub_pos.mpr hαn) hn_pos) (inv_pos.mpr hp'_pos)).mpr hp'_inv
    rwa [inv_div, inv_inv] at hlt
  set ε : ℝ := ((n : ℝ) - α) * p' - (n : ℝ)
  have hε : 0 < ε := sub_pos.mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ (sub_pos.mpr hαn)).mp hp'_gt)
  obtain ⟨hsumm_ker, _, _⟩ := summable_inv_latticeNorm_series n hε
  let ker : (Fin n → ℤ) → ℝ := fun k ↦ if k = 0 then 0 else latticeNorm k ^ (α - (n : ℝ))
  have hker_nn : ∀ k, 0 ≤ ker k := fun k ↦ by
    dsimp [ker]; split_ifs; exacts [le_rfl, Real.rpow_nonneg (latticeNorm_nonneg k) _]
  have hker_rpow_summ : Summable fun k : Fin n → ℤ ↦ ker k ^ p' := by
    refine summable_of_sum_le
      (c := ∑' k : {k : Fin n → ℤ // k ≠ 0}, latticeNorm k.1 ^ (-((n : ℝ) + ε)))
      (fun k ↦ Real.rpow_nonneg (hker_nn k) _) fun s ↦ ?_
    have herase : ∑ k ∈ s, ker k ^ p' = ∑ k ∈ s.erase 0, ker k ^ p' := by
      by_cases h0 : (0 : Fin n → ℤ) ∈ s
      · rw [← Finset.add_sum_erase _ _ h0,
          show ker 0 ^ p' = 0 by simp [ker, Real.zero_rpow hp'_pos.ne'], zero_add]
      · rw [Finset.erase_eq_of_notMem h0]
    let emb : ↥(s.erase 0) ↪ {k : Fin n → ℤ // k ≠ 0} :=
      ⟨fun x ↦ ⟨x.1, Finset.ne_of_mem_erase x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    rw [herase, ← Finset.sum_attach (s.erase 0)]
    have hmap : ∑ x ∈ (s.erase 0).attach, ker x.1 ^ p' =
        ∑ y ∈ (s.erase 0).attach.map emb, latticeNorm y.1 ^ (-((n : ℝ) + ε)) := by
      rw [Finset.sum_map]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [emb, ker, Finset.ne_of_mem_erase x.2, ↓reduceIte,
        ← Real.rpow_mul (latticeNorm_nonneg x.1)]; congr 1; dsimp [ε]; ring
    exact hmap.trans_le
      (hsumm_ker.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (latticeNorm_nonneg _) _)
  have hker_lp : eLpNorm ker (ENNReal.ofReal p') Measure.count < ⊤ := by
    rw [eLpNorm_ofReal_count_eq_tsum hp'_pos]
    have htsum_eq : ∑' k : Fin n → ℤ, ‖ker k‖ₑ ^ p' =
        ENNReal.ofReal (∑' k : Fin n → ℤ, ker k ^ p') := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ Real.rpow_nonneg (hker_nn k) _) hker_rpow_summ]
      exact tsum_congr fun k ↦ by
        rw [Real.eNorm_of_nonneg (hker_nn k),
          ENNReal.ofReal_rpow_of_nonneg (hker_nn k) hp'_pos.le]
    rw [htsum_eq, ENNReal.ofReal_rpow_of_nonneg
      (tsum_nonneg fun k ↦ Real.rpow_nonneg (hker_nn k) _) (one_div_nonneg.mpr hp'_pos.le)]
    exact ENNReal.ofReal_lt_top
  have hholder : discreteRieszPotentialENorm α b j ≤
      eLpNorm b (ENNReal.ofReal p) Measure.count *
        eLpNorm ker (ENNReal.ofReal p') Measure.count := by
      rw [discreteRieszPotentialENorm_def]
      refine ((tsum_congr fun i ↦ mul_comm _ _).trans_le
        (ENNReal.inner_le_Lp_mul_Lq_tsum _ _ hconj)).trans_eq ?_
      rw [eLpNorm_ofReal_count_eq_tsum hp_pos, eLpNorm_ofReal_count_eq_tsum hp'_pos]; congr 2
      exact ((Equiv.subRight j).tsum_eq
        (fun k ↦ ENNReal.ofReal (discreteRieszKernel n α k) ^ p')).trans (tsum_congr fun k ↦ by
          simp only [ker, discreteRieszKernel_def]; split_ifs; · simp
          · rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (latticeNorm_nonneg k) _)])
  have hENorm_lt : discreteRieszPotentialENorm α b j < ⊤ :=
    hholder.trans_lt (ENNReal.mul_lt_top hb hker_lp)
  have hsumm_abs : Summable (fun i : {i : Fin n → ℤ // i ≠ j} ↦
      ‖b i.1‖ / latticeNorm (i.1 - j) ^ ((n : ℝ) - α)) := by
    refine summable_of_sum_le (c := (discreteRieszPotentialENorm α b j).toReal)
      (fun i ↦ div_nonneg (norm_nonneg _) (Real.rpow_nonneg (latticeNorm_nonneg _) _)) fun s ↦ ?_
    have hsub : ENNReal.ofReal (∑ i ∈ s, ‖b i.1‖ / latticeNorm (i.1 - j) ^ ((n : ℝ) - α)) ≤
        discreteRieszPotentialENorm α b j := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        div_nonneg (norm_nonneg _) (Real.rpow_nonneg (latticeNorm_nonneg _) _)]
      have heq : ∑ i ∈ s, ENNReal.ofReal (‖b i.1‖ / latticeNorm (i.1 - j) ^ ((n : ℝ) - α)) =
          ∑ i ∈ s, ENNReal.ofReal (discreteRieszKernel n α (i.1 - j)) * ‖b i.1‖ₑ :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hij : i.1 - j ≠ 0 := sub_ne_zero.mpr i.2
          have hker_eq : discreteRieszKernel n α (i.1 - j) =
              (latticeNorm (i.1 - j) ^ ((n : ℝ) - α))⁻¹ := by
            rw [discreteRieszKernel_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hij h),
              ← Real.rpow_neg (latticeNorm_nonneg _), neg_sub]
          rw [div_eq_inv_mul, ← hker_eq,
            ENNReal.ofReal_mul (discreteRieszKernel_nonneg n α (i.1 - j)), ofReal_norm]
      rw [heq, ← Finset.sum_image (f := fun x ↦
          ENNReal.ofReal (discreteRieszKernel n α (x - j)) * ‖b x‖ₑ)
          (fun _ _ _ _ h ↦ Subtype.ext h), discreteRieszPotentialENorm_def]
      exact sum_le_tsum _
    simpa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦
      div_nonneg (norm_nonneg _) (Real.rpow_nonneg (latticeNorm_nonneg _) _))] using
      ENNReal.toReal_mono hENorm_lt.ne hsub
  exact ⟨hsumm_abs, hENorm_lt, hker_lp, (enorm_discreteRieszPotential_le α b j).trans hholder⟩

/-- Coordinate-product domination of the discrete Riesz potential ($n \ge 1$, $\alpha \le n$):
$|(I_\alpha b)(j)| \le
  \sum_{i \in \mathbb{Z}^n} |b(i)| \prod_{l=1}^n \max(1, |i_l - j_l|^{1 - \alpha/n})^{-1}$. -/
theorem norm_rieszPotential_le_tsum_prod_unitRieszKernel {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hαn : α ≤ (n : ℝ)) (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    ‖discreteRieszPotential α b j‖ₑ ≤
      ∑' i : Fin n → ℤ,
        (∏ l : Fin n, ENNReal.ofReal (discreteUnitRieszKernel (α / (n : ℝ)) (i l - j l))) *
          ‖b i‖ₑ := by
  refine (enorm_discreteRieszPotential_le α b j).trans ?_
  rw [discreteRieszPotentialENorm_def]; refine tsum_le_tsum fun i ↦ ?_; gcongr
  have hker := ENNReal.ofReal_le_ofReal
    (discreteRieszKernel_le_prod_discreteUnitRieszKernel hn hαn (i - j))
  rwa [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ discreteUnitRieszKernel_nonneg _ _)] at hker

/-- $\ell^q(\mathbb{Z}^n)$ coordinate-product domination of $I_\alpha b$ ($n \ge 1$,
$\alpha \le n$, $q > 0$). -/
theorem eLpNorm_rieszPotential_le_prod_unitRieszKernel {n : ℕ} (hn : 1 ≤ n)
    {α q : ℝ} (hαn : α ≤ (n : ℝ)) (hq : 0 < q) (b : (Fin n → ℤ) → ℂ) :
    eLpNorm (discreteRieszPotential α b) (ENNReal.ofReal q) Measure.count ≤
      (∑' j : Fin n → ℤ,
        (∑' i : Fin n → ℤ,
          (∏ l : Fin n, ENNReal.ofReal (discreteUnitRieszKernel (α / (n : ℝ)) (i l - j l))) *
            ‖b i‖ₑ) ^ q) ^ (1 / q) := by
  rw [eLpNorm_ofReal_count_eq_tsum hq]
  exact ENNReal.rpow_le_rpow
    (tsum_le_tsum fun j ↦
      ENNReal.rpow_le_rpow (norm_rieszPotential_le_tsum_prod_unitRieszKernel hn hαn b j) hq.le)
    (one_div_nonneg.mpr hq.le)

private def finConsEquivMain (m : ℕ) : (ℤ × (Fin m → ℤ)) ≃ (Fin (m + 1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv f := Fin.cons_self_tail f

private lemma unitRiesz_ennreal_lp_lq {γ p q : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₁ : 1 < p) (hpγ : p < γ⁻¹) (hpq : q⁻¹ = p⁻¹ - γ) :
    ∃ C > (0 : ℝ), ∀ f : ℤ → ℝ≥0∞,
      (∑' j : ℤ,
          (∑' i : ℤ, ENNReal.ofReal (discreteUnitRieszKernel γ (i - j)) * f i) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal C * (∑' i : ℤ, f i ^ p) ^ (1 / p) := by
  obtain ⟨C, hC_pos, hJ⟩ := discreteUnitRieszOp_lp_lq hγ₀ hγ₁ hp₁ hpγ hpq
  have hp₀ : 0 < p := zero_lt_one.trans hp₁
  have hγp : γ * p < 1 := (mul_lt_mul_of_pos_left hpγ hγ₀).trans_eq (mul_inv_cancel₀ hγ₀.ne')
  have hq_pos : 0 < q := inv_pos.mp (by
    rw [hpq, sub_pos, inv_eq_one_div, lt_div_iff₀ hp₀]; simpa [mul_comm] using hγp)
  refine ⟨C, hC_pos, fun f ↦ ?_⟩
  by_cases htop : (∑' i : ℤ, f i ^ p) ^ (1 / p) = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']; exact le_top
  have hlt_top : (∑' i : ℤ, f i ^ p) ^ (1 / p) < ⊤ := lt_top_iff_ne_top.mpr htop
  have hf_ne_top : ∀ i : ℤ, f i ≠ ⊤ := fun i hi ↦ by
    have hsum_top : ∑' k : ℤ, f k ^ p = ⊤ := top_unique
      ((show f i ^ p = ⊤ by rw [hi, ENNReal.top_rpow_of_pos hp₀]) ▸ le_tsum (fun k ↦ f k ^ p) i)
    rw [hsum_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp₀)] at htop; exact htop rfl
  let g : ℤ → ℂ := fun i ↦ ((f i).toReal : ℂ)
  have hg_enorm : ∀ i : ℤ, ‖g i‖ₑ = f i := fun i ↦ by
    simp only [g, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hf_ne_top i)]
  have hg_lp : eLpNorm g (ENNReal.ofReal p) Measure.count < ⊤ := by
    rw [eLpNorm_ofReal_count_eq_tsum hp₀]; simpa [hg_enorm] using hlt_top
  have hJg : ∀ j : ℤ, ‖discreteUnitRieszOp γ g j‖ₑ =
      ∑' i : ℤ, ENNReal.ofReal (discreteUnitRieszKernel γ (i - j)) * f i := fun j ↦ by
    have hsumm_real : Summable fun i : ℤ ↦ discreteUnitRieszKernel γ (i - j) * (f i).toReal :=
      (discreteUnitRieszOp_eq_add_rieszPotential hγ₀ hγ₁ hp₁ hpγ hg_lp j).1.congr fun i ↦ by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (discreteUnitRieszKernel_nonneg γ _), abs_of_nonneg ENNReal.toReal_nonneg]
    have hval : discreteUnitRieszOp γ g j =
        ((∑' i : ℤ, discreteUnitRieszKernel γ (i - j) * (f i).toReal : ℝ) : ℂ) := by
      rw [discreteUnitRieszOp_def, Complex.ofReal_tsum]; exact tsum_congr fun i ↦ by simp [g]
    have hnn : ∀ i : ℤ, 0 ≤ discreteUnitRieszKernel γ (i - j) * (f i).toReal := fun i ↦
      mul_nonneg (discreteUnitRieszKernel_nonneg γ _) ENNReal.toReal_nonneg
    rw [hval, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg hnn),
      ENNReal.ofReal_tsum_of_nonneg hnn hsumm_real]
    exact tsum_congr fun i ↦ by
      rw [ENNReal.ofReal_mul (discreteUnitRieszKernel_nonneg γ _),
        ENNReal.ofReal_toReal (hf_ne_top i)]
  have hJ_bound := hJ g
  rw [eLpNorm_ofReal_count_eq_tsum hq_pos, eLpNorm_ofReal_count_eq_tsum hp₀] at hJ_bound
  simpa [hJg, hg_enorm] using hJ_bound

private lemma tensorUnitRiesz_lp_lq {γ p q : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₁ : 1 < p) (hpγ : p < γ⁻¹) (hpq : q⁻¹ = p⁻¹ - γ) :
    ∃ C > (0 : ℝ), ∀ (m : ℕ) (u : (Fin m → ℤ) → ℝ≥0∞),
      (∑' j : Fin m → ℤ,
        (∑' i : Fin m → ℤ,
          (∏ l : Fin m, ENNReal.ofReal (discreteUnitRieszKernel γ (i l - j l))) * u i) ^ q) ^
          (1 / q) ≤
        ENNReal.ofReal (C ^ m) * (∑' i : Fin m → ℤ, u i ^ p) ^ (1 / p) := by
  obtain ⟨C, hC_pos, h1d⟩ := unitRiesz_ennreal_lp_lq hγ₀ hγ₁ hp₁ hpγ hpq
  have hp₀ : 0 < p := zero_lt_one.trans hp₁
  have hγp : γ * p < 1 := (mul_lt_mul_of_pos_left hpγ hγ₀).trans_eq (mul_inv_cancel₀ hγ₀.ne')
  have hq_pos : 0 < q := inv_pos.mp (by
    rw [hpq, sub_pos, inv_eq_one_div, lt_div_iff₀ hp₀]; simpa [mul_comm] using hγp)
  have hqp_ge : 1 ≤ q / p := (one_le_div hp₀).mpr ((inv_le_inv₀ hq_pos hp₀).mp (by linarith))
  refine ⟨C, hC_pos, fun m ↦ ?_⟩
  induction m with
  | zero =>
    intro u
    rw [tsum_eq_single (0 : Fin 0 → ℤ) (fun i hi ↦ False.elim (hi (Subsingleton.elim i 0))),
      tsum_eq_single (0 : Fin 0 → ℤ) (fun i hi ↦ False.elim (hi (Subsingleton.elim i 0))),
      tsum_eq_single (0 : Fin 0 → ℤ) (fun i hi ↦ False.elim (hi (Subsingleton.elim i 0)))]
    simp [← ENNReal.rpow_mul, hp₀.ne', hq_pos.ne']
  | succ m ih =>
    intro u
    let T : {k : ℕ} → ((Fin k → ℤ) → ℝ≥0∞) → (Fin k → ℤ) → ℝ≥0∞ := fun {k} w j ↦
      ∑' i : Fin k → ℤ,
        (∏ l : Fin k, ENNReal.ofReal (discreteUnitRieszKernel γ (i l - j l))) * w i
    let v : ℤ → (Fin m → ℤ) → ℝ≥0∞ := fun i₀ i' ↦ u (Fin.cons i₀ i')
    have hsplit : ∀ (j₀ : ℤ) (j' : Fin m → ℤ), T u (Fin.cons j₀ j') =
        ∑' i₀ : ℤ, ENNReal.ofReal (discreteUnitRieszKernel γ (i₀ - j₀)) * T (v i₀) j' :=
      fun j₀ j' ↦ by
        change ∑' i : Fin (m + 1) → ℤ, _ = _
        rw [← (finConsEquivMain m).tsum_eq, tsum_prod']
        refine tsum_congr fun i₀ ↦ ?_
        rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun i' ↦ ?_
        simp only [v, finConsEquivMain, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
          Fin.cons_succ, mul_assoc]
    change (∑' j : Fin (m + 1) → ℤ, T u j ^ q) ^ (1 / q) ≤ _
    have hLHS : ∑' j : Fin (m + 1) → ℤ, T u j ^ q = ∑' j' : Fin m → ℤ, ∑' j₀ : ℤ,
        (∑' i₀ : ℤ, ENNReal.ofReal (discreteUnitRieszKernel γ (i₀ - j₀)) * T (v i₀) j') ^ q := by
      rw [← (finConsEquivMain m).tsum_eq, tsum_prod', tsum_comm]
      exact tsum_congr fun j' ↦ tsum_congr fun j₀ ↦ by simp [finConsEquivMain, hsplit]
    have h1d_pow : ∀ j' : Fin m → ℤ, ∑' j₀ : ℤ,
          (∑' i₀ : ℤ, ENNReal.ofReal (discreteUnitRieszKernel γ (i₀ - j₀)) * T (v i₀) j') ^ q ≤
        ENNReal.ofReal C ^ q * (∑' i₀ : ℤ, T (v i₀) j' ^ p) ^ (q / p) := fun j' ↦ by
      have h := ENNReal.rpow_le_rpow (h1d (fun i₀ ↦ T (v i₀) j')) hq_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at h
      simpa [div_eq_mul_inv, mul_comm q] using h
    have hstep1 : (∑' j : Fin (m + 1) → ℤ, T u j ^ q) ^ (1 / q) ≤
        ENNReal.ofReal C *
          (∑' j' : Fin m → ℤ, (∑' i₀ : ℤ, T (v i₀) j' ^ p) ^ (q / p)) ^ (1 / q) := by
      have hsum := tsum_le_tsum h1d_pow
      rw [ENNReal.tsum_mul_left, ← hLHS] at hsum
      have hr := ENNReal.rpow_le_rpow hsum (one_div_nonneg.mpr hq_pos.le)
      rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hr
    have hmink : (∑' j' : Fin m → ℤ, (∑' i₀ : ℤ, T (v i₀) j' ^ p) ^ (q / p)) ^ (p / q) ≤
        ∑' i₀ : ℤ, (∑' j' : Fin m → ℤ, T (v i₀) j' ^ q) ^ (p / q) := by
      have hm := TauCeti.lintegral_Lp_lintegral_le
        (μ := (Measure.count : Measure (Fin m → ℤ))) (ν := (Measure.count : Measure ℤ))
        (f := fun j' i₀ ↦ T (v i₀) j' ^ p) (measurable_of_countable _).aemeasurable hqp_ge
      simp only [lintegral_count, one_div, inv_div] at hm
      refine hm.trans_eq (tsum_congr fun i₀ ↦ ?_)
      congr 1; exact tsum_congr fun j' ↦ by rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp₀.ne']
    have hih_pow : ∑' i₀ : ℤ, (∑' j' : Fin m → ℤ, T (v i₀) j' ^ q) ^ (p / q) ≤
        ENNReal.ofReal (C ^ m) ^ p * ∑' i : Fin (m + 1) → ℤ, u i ^ p := by
      have hterm : ∀ i₀ : ℤ, (∑' j' : Fin m → ℤ, T (v i₀) j' ^ q) ^ (p / q) ≤
          ENNReal.ofReal (C ^ m) ^ p * ∑' i' : Fin m → ℤ, v i₀ i' ^ p := fun i₀ ↦ by
        have h := ENNReal.rpow_le_rpow (ih (v i₀)) hp₀.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp₀.ne', ENNReal.rpow_one] at h
        simpa [div_eq_mul_inv, mul_comm p] using h
      refine (tsum_le_tsum hterm).trans_eq (ENNReal.tsum_mul_left.trans ?_)
      rw [← (finConsEquivMain m).tsum_eq, tsum_prod']; rfl
    have hr_mink := ENNReal.rpow_le_rpow (hmink.trans hih_pow) (one_div_nonneg.mpr hp₀.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₀.le)] at hr_mink
    conv_lhs at hr_mink => rw [← ENNReal.rpow_mul]
    conv_rhs at hr_mink => rw [← ENNReal.rpow_mul, mul_one_div_cancel hp₀.ne', ENNReal.rpow_one]
    rw [show p / q * (1 / p) = 1 / q by field_simp [hp₀.ne', hq_pos.ne']] at hr_mink
    exact hstep1.trans ((mul_le_mul_right hr_mink _).trans_eq
      (by rw [← mul_assoc, ← ENNReal.ofReal_mul hC_pos.le, pow_succ']))

/-- Strong-type $(p, q)$ boundedness of the discrete Riesz potential $I_\alpha$ on $\mathbb{Z}^n$:
for $0 < \alpha < n$, $1 < p < n/\alpha$, and $q^{-1} = p^{-1} - \alpha / n$, there exists
$C > 0$ depending only on $n$, $\alpha$, $p$, and $q$ such that every $b \in \ell^p(\mathbb{Z}^n)$
satisfies $|(I_\alpha b)(j)| < \infty$ at every $j \in \mathbb{Z}^n$ (with absolute series
convergence) and $\|I_\alpha b\|_{\ell^q(\mathbb{Z}^n)} \le C \|b\|_{\ell^p(\mathbb{Z}^n)}$. -/
theorem discreteRieszPotential_lp_lq {n : ℕ} {α p q : ℝ}
    (hα₀ : 0 < α) (hαn : α < (n : ℝ)) (hp₁ : 1 < p) (hpα : p < (n : ℝ) / α)
    (hpq : q⁻¹ = p⁻¹ - α / (n : ℝ)) :
    ∃ C > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ,
      eLpNorm b (ENNReal.ofReal p) Measure.count < ⊤ →
        (∀ j : Fin n → ℤ,
          Summable (fun i : {i : Fin n → ℤ // i ≠ j} ↦
            ‖b i.1‖ / latticeNorm (i.1 - j) ^ ((n : ℝ) - α)) ∧
          discreteRieszPotentialENorm α b j < ⊤) ∧
        eLpNorm (discreteRieszPotential α b) (ENNReal.ofReal q) Measure.count ≤
          ENNReal.ofReal C * eLpNorm b (ENNReal.ofReal p) Measure.count := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα₀.trans hαn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := hα₀.trans hαn
  have hp₀ : 0 < p := zero_lt_one.trans hp₁
  have hq_pos : 0 < q := sobolev_rpow_pos hα₀ hαn hp₀ hpα hpq
  obtain ⟨C₁, hC₁_pos, hT⟩ := tensorUnitRiesz_lp_lq (div_pos hα₀ hn_pos)
    ((div_lt_one hn_pos).mpr hαn) hp₁ (by rwa [inv_div]) hpq
  refine ⟨C₁ ^ n, pow_pos hC₁_pos n, fun b hb ↦ ⟨fun j ↦ ?_, ?_⟩⟩
  · obtain ⟨hsumm, hfin, _, _⟩ := rieszPotential_holder_pointwise_le hα₀ hαn hp₁ hpα hb j
    exact ⟨hsumm, hfin⟩
  · exact (eLpNorm_rieszPotential_le_prod_unitRieszKernel hn hαn.le hq_pos b).trans
      ((hT n fun i ↦ ‖b i‖ₑ).trans_eq (by rw [eLpNorm_ofReal_count_eq_tsum hp₀]))

/-! ### 3. Boundedness $H^p(\mathbb{Z}^n) \to \ell^q(\mathbb{Z}^n)$ of $I_\alpha$ -/

/-- Termwise unconditionally convergent series representation
$(I_\alpha b)(j) = \sum_{k=0}^\infty \lambda_k (I_\alpha a_k)(j)$ for an $H^p(\mathbb{Z}^n)$
atomic decomposition $b = \sum_k \lambda_k a_k$, obtained via continuous embedding
$H^p(\mathbb{Z}^n) \hookrightarrow \ell^{p_0}(\mathbb{Z}^n)$ for $1 < p_0 < n / \alpha$. -/
theorem hasSum_discreteRieszPotential_of_atomic_decomp {n : ℕ} {α p p₀ : ℝ}
    (hα₀ : 0 < α) (hαn : α < (n : ℝ)) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hp₀_gt1 : 1 < p₀) (hp₀_lt : p₀ < (n : ℝ) / α) {b : (Fin n → ℤ) → ℂ}
    {k₀ : ℕ → Fin n → ℤ} {m : ℕ → ℕ} {a : ℕ → (Fin n → ℤ) → ℂ} {lam : ℕ → ℂ}
    (ha : ∀ k : ℕ, IsDiscreteAtom p (k₀ k) (m k) (a k)) (hlam : (∑' k : ℕ, ‖lam k‖ₑ ^ p) < ⊤)
    (hconv : Filter.Tendsto
      (fun N : ℕ ↦ discreteHardyEQuasinorm p (b - ∑ k ∈ Finset.range N, lam k • a k))
      Filter.atTop (𝓝 0)) (j : Fin n → ℤ) :
    HasSum (fun k : ℕ ↦ lam k * discreteRieszPotential α (a k) j)
      (discreteRieszPotential α b j) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα₀.trans hαn))
  have ha_lp1 : ∀ k : ℕ, eLpNorm (a k) (ENNReal.ofReal p₀) Measure.count ≤ 1 := fun k ↦ by
    rw [eLpNorm_ofReal_count_eq_tsum (zero_lt_one.trans hp₀_gt1)]
    have hemb := ENNReal.Lq_le_Lp_tsum (fun i ↦ ‖a k i‖ₑ) zero_lt_one hp₀_gt1.le
    have h1 := (ha k).eLpNorm_one_le_one hp₀ hp₁
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, eLpNorm_ofReal_count_eq_tsum zero_lt_one,
      div_one, ENNReal.rpow_one, ENNReal.ofReal_one] at h1
    simpa only [ENNReal.rpow_one, div_one] using
      hemb.trans (by simpa only [ENNReal.rpow_one, div_one] using h1)
  have ha_lp : ∀ k : ℕ, eLpNorm (a k) (ENNReal.ofReal p₀) Measure.count < ⊤ := fun k ↦
    (ha_lp1 k).trans_lt ENNReal.one_lt_top
  have htend := discreteRieszPotential_tsum_of_tendsto_eLpNorm hn hα₀ hαn hp₀_gt1 hp₀_lt ha_lp
    (tendsto_eLpNorm_of_tendsto_discreteHardyEQuasinorm hp₀ (hp₁.trans hp₀_gt1.le) hconv) j
  have hlam1_lt : ∑' k : ℕ, ‖lam k‖ₑ < ⊤ := by
    have hemb := ENNReal.Lq_le_Lp_tsum (fun k ↦ ‖lam k‖ₑ) hp₀ hp₁
    simp only [ENNReal.rpow_one, div_one] at hemb
    exact hemb.trans_lt (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp₀.le) hlam.ne)
  have hsumm_lam : Summable (fun k : ℕ ↦ ‖lam k‖) := by
    refine summable_of_sum_le (c := (∑' k : ℕ, ‖lam k‖ₑ).toReal)
      (fun _ ↦ norm_nonneg _) fun s ↦ ?_
    have hs : ENNReal.ofReal (∑ k ∈ s, ‖lam k‖) ≤ ∑' k : ℕ, ‖lam k‖ₑ := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
      exact (Finset.sum_congr rfl fun k _ ↦ ofReal_norm (lam k)).trans_le (sum_le_tsum s)
    simpa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] using
      ENNReal.toReal_mono hlam1_lt.ne hs
  let ker : (Fin n → ℤ) → ℝ := fun k ↦ if k = 0 then 0 else latticeNorm k ^ (α - (n : ℝ))
  let K : ℝ≥0∞ := eLpNorm ker (ENNReal.ofReal (p₀ / (p₀ - 1))) Measure.count
  have hK_lt : K < ⊤ :=
    (rieszPotential_holder_pointwise_le hα₀ hαn hp₀_gt1 hp₀_lt (ha_lp 0) j).2.2.1
  have hIa_le : ∀ k : ℕ, ‖discreteRieszPotential α (a k) j‖ ≤ K.toReal := fun k ↦ by
    have hpt := (rieszPotential_holder_pointwise_le hα₀ hαn hp₀_gt1 hp₀_lt (ha_lp k) j).2.2.2
    have hleK : ‖discreteRieszPotential α (a k) j‖ₑ ≤ K :=
      hpt.trans ((mul_le_of_le_one_left bot_le (ha_lp1 k)).trans_eq (by simp [K, ker]))
    simpa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.toReal_mono hK_lt.ne hleK
  have hsumm_term : Summable (fun k : ℕ ↦ lam k * discreteRieszPotential α (a k) j) :=
    Summable.of_norm_bounded (hsumm_lam.mul_right K.toReal) fun k ↦
      (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hIa_le k) (norm_nonneg _))
  exact tendsto_nhds_unique hsumm_term.hasSum.tendsto_sum_nat htend ▸ hsumm_term.hasSum

/-- Pointwise series domination
$|(I_\alpha b)(j)| \le \sum_{k=0}^\infty |\lambda_k| |(I_\alpha a_k)(j)|$ for an atomic
decomposition of $b \in H^p(\mathbb{Z}^n)$. -/
theorem enorm_discreteRieszPotential_le_tsum_atoms {n : ℕ} {α p p₀ : ℝ}
    (hα₀ : 0 < α) (hαn : α < (n : ℝ)) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hp₀_gt1 : 1 < p₀) (hp₀_lt : p₀ < (n : ℝ) / α) {b : (Fin n → ℤ) → ℂ}
    {k₀ : ℕ → Fin n → ℤ} {m : ℕ → ℕ} {a : ℕ → (Fin n → ℤ) → ℂ} {lam : ℕ → ℂ}
    (ha : ∀ k : ℕ, IsDiscreteAtom p (k₀ k) (m k) (a k)) (hlam : (∑' k : ℕ, ‖lam k‖ₑ ^ p) < ⊤)
    (hconv : Filter.Tendsto
      (fun N : ℕ ↦ discreteHardyEQuasinorm p (b - ∑ k ∈ Finset.range N, lam k • a k))
      Filter.atTop (𝓝 0)) (j : Fin n → ℤ) :
    ‖discreteRieszPotential α b j‖ₑ ≤
      ∑' k : ℕ, ‖lam k‖ₑ * ‖discreteRieszPotential α (a k) j‖ₑ := by
  rw [← (hasSum_discreteRieszPotential_of_atomic_decomp hα₀ hαn hp₀ hp₁ hp₀_gt1 hp₀_lt
    ha hlam hconv j).tsum_eq]
  exact eNorm_tsum_le_tsum_eNorm.trans_eq (tsum_congr fun k ↦ eNorm_mul _ _)

/-- Minkowski $\ell^q(\mathbb{Z}^n)$ triangle inequality ($1 \le q$) for atomic series:
$\|I_\alpha b\|_{\ell^q(\mathbb{Z}^n)} \le
  \sum_{k=0}^\infty |\lambda_k| \|I_\alpha a_k\|_{\ell^q(\mathbb{Z}^n)}$. -/
theorem eLpNorm_rieszPotential_le_tsum_of_one_le {n : ℕ} {α q : ℝ} (hq : 1 ≤ q)
    {b : (Fin n → ℤ) → ℂ} {a : ℕ → (Fin n → ℤ) → ℂ} {lam : ℕ → ℂ}
    (hpt : ∀ j : Fin n → ℤ,
      ‖discreteRieszPotential α b j‖ₑ ≤
        ∑' k : ℕ, ‖lam k‖ₑ * ‖discreteRieszPotential α (a k) j‖ₑ) :
    eLpNorm (discreteRieszPotential α b) (ENNReal.ofReal q) Measure.count ≤
      ∑' k : ℕ,
        ‖lam k‖ₑ * eLpNorm (discreteRieszPotential α (a k)) (ENNReal.ofReal q) Measure.count := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  rw [eLpNorm_ofReal_count_eq_tsum hq_pos]
  have hmink := TauCeti.lintegral_Lp_lintegral_le
    (μ := (Measure.count : Measure (Fin n → ℤ))) (ν := (Measure.count : Measure ℕ))
    (f := fun j k ↦ ‖lam k‖ₑ * ‖discreteRieszPotential α (a k) j‖ₑ)
    (measurable_of_countable _).aemeasurable hq
  simp only [lintegral_count] at hmink
  refine (ENNReal.rpow_le_rpow (tsum_le_tsum fun j ↦ ENNReal.rpow_le_rpow (hpt j) hq_pos.le)
    (one_div_nonneg.mpr hq_pos.le)).trans (hmink.trans_eq (tsum_congr fun k ↦ ?_))
  rw [eLpNorm_ofReal_count_eq_tsum hq_pos]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ENNReal.tsum_mul_left,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]

/-- Subadditive $\ell^q(\mathbb{Z}^n)$ bound ($0 < q \le 1$) for atomic series:
$\|I_\alpha b\|_{\ell^q(\mathbb{Z}^n)}^q \le
  \sum_{k=0}^\infty |\lambda_k|^q \|I_\alpha a_k\|_{\ell^q(\mathbb{Z}^n)}^q$. -/
theorem eLpNorm_rieszPotential_rpow_le_tsum_of_lt_one {n : ℕ} {α q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q ≤ 1) {b : (Fin n → ℤ) → ℂ} {a : ℕ → (Fin n → ℤ) → ℂ} {lam : ℕ → ℂ}
    (hpt : ∀ j : Fin n → ℤ,
      ‖discreteRieszPotential α b j‖ₑ ≤
        ∑' k : ℕ, ‖lam k‖ₑ * ‖discreteRieszPotential α (a k) j‖ₑ) :
    eLpNorm (discreteRieszPotential α b) (ENNReal.ofReal q) Measure.count ^ q ≤
      ∑' k : ℕ, ‖lam k‖ₑ ^ q *
        eLpNorm (discreteRieszPotential α (a k)) (ENNReal.ofReal q) Measure.count ^ q := by
  have hsub : ∀ u : ℕ → ℝ≥0∞, (∑' k : ℕ, u k) ^ q ≤ ∑' k : ℕ, u k ^ q := fun u ↦ by
    have hr := ENNReal.rpow_le_rpow (ENNReal.Lq_le_Lp_tsum u hq₀ hq₁) hq₀.le
    simpa only [ENNReal.rpow_one, div_one, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq₀.ne'] using hr
  have heq : ∀ f : (Fin n → ℤ) → ℂ,
      eLpNorm f (ENNReal.ofReal q) Measure.count ^ q = ∑' j : Fin n → ℤ, ‖f j‖ₑ ^ q := fun f ↦ by
    rw [eLpNorm_ofReal_count_eq_tsum hq₀, ← ENNReal.rpow_mul, one_div_mul_cancel hq₀.ne',
      ENNReal.rpow_one]
  rw [heq]
  refine ((tsum_le_tsum fun j ↦ (ENNReal.rpow_le_rpow (hpt j) hq₀.le).trans (hsub _)).trans_eq ?_)
  rw [tsum_comm]
  exact tsum_congr fun k ↦ (tsum_congr fun j ↦ ENNReal.mul_rpow_of_nonneg _ _ hq₀.le).trans
    (by rw [ENNReal.tsum_mul_left, heq])

/-- $\ell^p(\mathbb{N}) \hookrightarrow \ell^{\min(1, q)}(\mathbb{N})$ sequence embedding for
$0 < p \le \min(1, q)$. -/
theorem tsum_rpow_min_one_le_rpow {p q : ℝ} (hp₀ : 0 < p) (hpq : p ≤ q) (hp₁ : p ≤ 1)
    (lam : ℕ → ℂ) :
    (∑' k : ℕ, ‖lam k‖ₑ ^ min (1 : ℝ) q) ^ (1 / min (1 : ℝ) q) ≤
      (∑' k : ℕ, ‖lam k‖ₑ ^ p) ^ (1 / p) :=
  ENNReal.Lq_le_Lp_tsum (fun k ↦ ‖lam k‖ₑ) hp₀ (le_min hp₁ hpq)

/-- Main theorem: boundedness of the discrete Riesz potential $I_\alpha$ from $H^p(\mathbb{Z}^n)$
to $\ell^q(\mathbb{Z}^n)$ for $0 < \alpha < n$, $0 < p \le 1$, and $q^{-1} = p^{-1} - \alpha / n$.
There exists $C > 0$ depending only on $n$, $\alpha$, $p$, and $q$ such that
$\|I_\alpha b\|_{\ell^q(\mathbb{Z}^n)} \le C \|b\|_{H^p(\mathbb{Z}^n)}$ for all
$b : \mathbb{Z}^n \to \mathbb{C}$. -/
theorem discreteRieszPotential_hardy_lq_bound {n : ℕ} {α p q : ℝ}
    (hα₀ : 0 < α) (hαn : α < (n : ℝ)) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hpq : q⁻¹ = p⁻¹ - α / (n : ℝ)) :
    ∃ C > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ,
      eLpNorm (discreteRieszPotential α b) (ENNReal.ofReal q) Measure.count ≤
        ENNReal.ofReal C * discreteHardyEQuasinorm p b := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα₀.trans hαn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := hα₀.trans hαn
  have hnα_gt1 : 1 < (n : ℝ) / α := (one_lt_div hα₀).mpr hαn
  have hq_pos : 0 < q := sobolev_rpow_pos hα₀ hαn hp₀ (hp₁.trans_lt hnα_gt1) hpq
  have hpq_lt : p < q := (inv_lt_inv₀ hq_pos hp₀).mp (by rw [hpq]; linarith [div_pos hα₀ hn_pos])
  let p₀ : ℝ := (1 + (n : ℝ) / α) / 2
  obtain ⟨C₁, hC₁_pos, hdecomp⟩ := discreteHardy_atomic_decomposition hn hp₀ hp₁
  obtain ⟨C₂, hC₂_pos, hatom_bound⟩ := eLpNorm_discreteRieszPotential_atom_le hα₀ hαn hp₀ hp₁ hpq
  let C : ℝ := C₂ * C₁ ^ (1 / p)
  have hC_pos : 0 < C := mul_pos hC₂_pos (Real.rpow_pos_of_pos hC₁_pos _)
  refine ⟨C, hC_pos, fun b ↦ ?_⟩
  by_cases hb : MemDiscreteHardy p b
  · obtain ⟨k₀, m, a, lam, hatom, hlam_bound, hconv⟩ := hdecomp b hb
    have hlam_lt : ∑' k : ℕ, ‖lam k‖ₑ ^ p < ⊤ :=
      hlam_bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hp₀.le hb.2.ne))
    have hpt := enorm_discreteRieszPotential_le_tsum_atoms hα₀ hαn hp₀ hp₁
      (p₀ := p₀) (by dsimp [p₀]; linarith) (by dsimp [p₀]; linarith) hatom hlam_lt hconv
    have hlam_p : (∑' k : ℕ, ‖lam k‖ₑ ^ p) ^ (1 / p) ≤
        ENNReal.ofReal (C₁ ^ (1 / p)) * discreteHardyEQuasinorm p b := by
      refine (ENNReal.rpow_le_rpow hlam_bound (one_div_nonneg.mpr hp₀.le)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₀.le), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp₀.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg hC₁_pos.le (one_div_nonneg.mpr hp₀.le)]
    have hmin_bound := (tsum_rpow_min_one_le_rpow hp₀ hpq_lt.le hp₁ lam).trans hlam_p
    have hC_eq : ENNReal.ofReal C₂ * ENNReal.ofReal (C₁ ^ (1 / p)) = ENNReal.ofReal C :=
      (ENNReal.ofReal_mul hC₂_pos.le).symm
    rcases le_or_gt 1 q with hq1 | hq1
    · rw [min_eq_left hq1, div_one, ENNReal.rpow_one] at hmin_bound
      simp_rw [ENNReal.rpow_one] at hmin_bound
      refine ((eLpNorm_rieszPotential_le_tsum_of_one_le hq1 hpt).trans
        (tsum_le_tsum fun k ↦ mul_le_mul_right (hatom_bound (k₀ k) (m k) (a k) (hatom k))
          _)).trans ?_
      rw [ENNReal.tsum_mul_right, mul_comm]
      exact (mul_le_mul_right hmin_bound _).trans_eq (by rw [← mul_assoc, hC_eq])
    · rw [min_eq_right hq1.le] at hmin_bound
      have hrpow_le : eLpNorm (discreteRieszPotential α b) (ENNReal.ofReal q) Measure.count ^ q ≤
          ENNReal.ofReal C₂ ^ q * ∑' k : ℕ, ‖lam k‖ₑ ^ q := by
        have hstep : eLpNorm (discreteRieszPotential α b) (ENNReal.ofReal q) Measure.count ^ q ≤
            ∑' k : ℕ, ‖lam k‖ₑ ^ q * ENNReal.ofReal C₂ ^ q :=
          (eLpNorm_rieszPotential_rpow_le_tsum_of_lt_one hq_pos hq1.le hpt).trans
            (tsum_le_tsum fun k ↦ mul_le_mul_right
              (ENNReal.rpow_le_rpow (hatom_bound (k₀ k) (m k) (a k) (hatom k)) hq_pos.le) _)
        exact hstep.trans_eq (by rw [ENNReal.tsum_mul_right, mul_comm])
      have hroot := ENNReal.rpow_le_rpow hrpow_le (one_div_nonneg.mpr hq_pos.le)
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hroot
      exact hroot.trans ((mul_le_mul_right hmin_bound _).trans_eq (by rw [← mul_assoc, hC_eq]))
  · rw [memDiscreteHardy_def] at hb
    rw [top_unique (le_of_not_gt fun hlt ↦ hb ⟨hp₀, hlt⟩),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']; exact le_top

/-- Explicit $H^p(\mathbb{Z}^n)$ membership corollary: for $0 < \alpha < n$, $0 < p \le 1$, and
$q^{-1} = p^{-1} - \alpha / n$, every $b \in H^p(\mathbb{Z}^n)$ satisfies absolute convergence of
$(I_\alpha b)(j)$ at every $j \in \mathbb{Z}^n$, finiteness
$\|I_\alpha b\|_{\ell^q(\mathbb{Z}^n)} < \infty$, and the real-valued norm inequality
$\|I_\alpha b\|_{\ell^q(\mathbb{Z}^n)} \le C \|b\|_{H^p(\mathbb{Z}^n)}$. -/
theorem memLp_discreteRieszPotential_of_memDiscreteHardy {n : ℕ} {α p q : ℝ}
    (hα₀ : 0 < α) (hαn : α < (n : ℝ)) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hpq : q⁻¹ = p⁻¹ - α / (n : ℝ)) :
    ∃ C > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ, MemDiscreteHardy p b →
      (∀ j : Fin n → ℤ,
        Summable (fun i : {i : Fin n → ℤ // i ≠ j} ↦
          ‖b i.1‖ / latticeNorm (i.1 - j) ^ ((n : ℝ) - α)) ∧
        discreteRieszPotentialENorm α b j < ⊤) ∧
      eLpNorm (discreteRieszPotential α b) (ENNReal.ofReal q) Measure.count < ⊤ ∧
      (eLpNorm (discreteRieszPotential α b) (ENNReal.ofReal q) Measure.count).toReal ≤
        C * (discreteHardyEQuasinorm p b).toReal := by
  let p₀ : ℝ := (1 + (n : ℝ) / α) / 2
  have hnα_gt1 : 1 < (n : ℝ) / α := (one_lt_div hα₀).mpr hαn
  have hp₀_ge : p ≤ p₀ := hp₁.trans (by dsimp [p₀]; linarith)
  obtain ⟨C, hC_pos, hbound⟩ := discreteRieszPotential_hardy_lq_bound hα₀ hαn hp₀ hp₁ hpq
  refine ⟨C, hC_pos, fun b hb ↦ ?_⟩
  have hb_lp₀ : eLpNorm b (ENNReal.ofReal p₀) Measure.count < ⊤ :=
    (eLpNorm_le_of_le_discreteHardyEQuasinorm hp₀ hp₀_ge b).trans_lt hb.2
  have hIq_lt := (hbound b).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb.2)
  have hreal : (eLpNorm (discreteRieszPotential α b) (ENNReal.ofReal q) Measure.count).toReal ≤
      C * (discreteHardyEQuasinorm p b).toReal := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le] using
      ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb.2).ne (hbound b)
  refine ⟨fun j ↦ ?_, hIq_lt, hreal⟩
  obtain ⟨hsumm, hfin, _, _⟩ := rieszPotential_holder_pointwise_le hα₀ hαn
    (by dsimp [p₀]; linarith) (by dsimp [p₀]; linarith) hb_lp₀ j
  exact ⟨hsumm, hfin⟩

/-! ### 4. Non-Vacuity on the $H^1(\mathbb{Z}^n)$ Dipole and Endpoint Contrast -/

/-- Intended-domain joint non-vacuity check: in every dimension $n \ge 1$ and for any
$0 < \alpha < n$, the nonzero lattice dipole $b = \delta_0 - \delta_{e_0}$ satisfies
$b \in H^1(\mathbb{Z}^n)$ with $0 < \|b\|_{H^1} < \infty$, $(I_\alpha b)(0) = -1 \ne 0$, and
$0 < \|I_\alpha b\|_{\ell^{n/(n-\alpha)}(\mathbb{Z}^n)} \le
  C \|b\|_{H^1(\mathbb{Z}^n)} < \infty$. -/
theorem exists_nonzero_dipole_rieszPotential_hardy_bound {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα₀ : 0 < α) (hαn : α < (n : ℝ)) :
    ∃ (b : (Fin n → ℤ) → ℂ) (C : ℝ), 0 < C ∧ b ≠ 0 ∧ MemDiscreteHardy 1 b ∧
      0 < discreteHardyEQuasinorm 1 b ∧ discreteHardyEQuasinorm 1 b < ⊤ ∧
      discreteRieszPotential α b 0 = -1 ∧ discreteRieszPotential α b ≠ 0 ∧
      0 < eLpNorm (discreteRieszPotential α b)
        (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α))) Measure.count ∧
      eLpNorm (discreteRieszPotential α b)
        (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α))) Measure.count < ⊤ ∧
      eLpNorm (discreteRieszPotential α b)
        (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α))) Measure.count ≤
        ENNReal.ofReal C * discreteHardyEQuasinorm 1 b := by
  let e₀ : Fin n → ℤ := Pi.single ⟨0, hn⟩ 1
  let b : (Fin n → ℤ) → ℂ := fun j ↦ (if j = 0 then (1 : ℂ) else 0) - (if j = e₀ then 1 else 0)
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrArg (fun f : Fin n → ℤ ↦ f ⟨0, hn⟩) h
  have hb0 : b 0 = 1 := by simp [b, he₀_ne.symm]
  have hb_ne : b ≠ 0 := fun h ↦ by simpa [hb0] using congrArg (fun f : (Fin n → ℤ) → ℂ ↦ f 0) h
  have hb_mem : MemDiscreteHardy 1 b := memDiscreteHardy_one_dipole hn
  have hb_pos : 0 < discreteHardyEQuasinorm 1 b := by
    refine zero_lt_one.trans_le (le_trans ?_ (eLpNorm_le_discreteHardyEQuasinorm 1 b))
    rw [eLpNorm_ofReal_count_eq_tsum zero_lt_one, div_one, ENNReal.rpow_one]
    simp_rw [ENNReal.rpow_one]; exact (show ‖b 0‖ₑ = 1 by simp [hb0]) ▸ le_tsum (fun j ↦ ‖b j‖ₑ) 0
  have hI0 : discreteRieszPotential α b 0 = -1 := by
    rw [discreteRieszPotential_def, tsum_eq_single e₀]
    · have hsq : ∑ l : Fin n, (e₀ l : ℝ) ^ 2 = 1 :=
        Finset.sum_eq_single ⟨0, hn⟩ (fun l _ hl ↦ by simp [e₀, Pi.single_eq_of_ne hl])
          (fun h ↦ False.elim (h (Finset.mem_univ _))) |>.trans (by simp [e₀])
      have hnorm_e₀ : latticeNorm e₀ = 1 := by
        simp [latticeNorm_def, PaperLib.Lattice.cast_latticeNormSq, hsq]
      simp [discreteRieszKernel_def, he₀_ne, hnorm_e₀, b]
    · intro i hi; by_cases hi0 : i = 0 <;> simp [b, hi0, hi]
  have hI_ne : discreteRieszPotential α b ≠ 0 := fun h ↦ by
    simpa [hI0] using congrArg (fun f : (Fin n → ℤ) → ℂ ↦ f 0) h
  set q : ℝ := (n : ℝ) / ((n : ℝ) - α)
  have hq_pos : 0 < q := div_pos (by exact_mod_cast hn) (sub_pos.mpr hαn)
  have hpq : q⁻¹ = (1 : ℝ)⁻¹ - α / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    dsimp [q]; field_simp [hn_pos.ne']
  obtain ⟨C, hC_pos, hbound⟩ :=
    discreteRieszPotential_hardy_lq_bound hα₀ hαn zero_lt_one le_rfl hpq
  have hIq_pos : 0 < eLpNorm (discreteRieszPotential α b) (ENNReal.ofReal q) Measure.count := by
    rw [eLpNorm_ofReal_count_eq_tsum hq_pos]
    have htsum : (1 : ℝ≥0∞) ≤ ∑' j : Fin n → ℤ, ‖discreteRieszPotential α b j‖ₑ ^ q :=
      (show (1 : ℝ≥0∞) ≤ ‖discreteRieszPotential α b 0‖ₑ ^ q by
        rw [hI0, eNorm_neg, eNorm_one, ENNReal.one_rpow]).trans
        (le_tsum (fun j ↦ ‖discreteRieszPotential α b j‖ₑ ^ q) 0)
    exact zero_lt_one.trans_le ((ENNReal.one_rpow (1 / q)).symm.trans_le
      (ENNReal.rpow_le_rpow htsum (one_div_nonneg.mpr hq_pos.le)))
  exact ⟨b, C, hC_pos, hb_ne, hb_mem, hb_pos, hb_mem.2, hI0, hI_ne, hIq_pos,
    (hbound b).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb_mem.2), hbound b⟩

/-- Endpoint contrast: for $n \ge 1$ and $\alpha < n$, the unit point mass
$\delta_0 \in \ell^1(\mathbb{Z}^n)$ has $\|\delta_0\|_{\ell^1(\mathbb{Z}^n)} = 1 < \infty$,
whereas $\|I_\alpha \delta_0\|_{\ell^{n/(n-\alpha)}(\mathbb{Z}^n)} = \infty$, illustrating that
$H^1(\mathbb{Z}^n)$ cancellation is essential. -/
theorem single_pointMass_l1_not_rieszPotential_lq {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hαn : α < (n : ℝ)) :
    eLpNorm (fun i : Fin n → ℤ ↦ if i = 0 then (1 : ℂ) else 0) 1 Measure.count = 1 ∧
    eLpNorm (discreteRieszPotential α (fun i : Fin n → ℤ ↦ if i = 0 then (1 : ℂ) else 0))
      (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α))) Measure.count = ⊤ := by
  let d0 : (Fin n → ℤ) → ℂ := fun i ↦ if i = 0 then 1 else 0
  have hd0_l1 : eLpNorm d0 1 Measure.count = 1 := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
      eLpNorm_ofReal_count_eq_tsum zero_lt_one, div_one, ENNReal.rpow_one]
    simp_rw [ENNReal.rpow_one]; rw [tsum_eq_single 0 fun i hi ↦ by simp [d0, hi]]; simp [d0]
  have hq_pos : 0 < (n : ℝ) / ((n : ℝ) - α) := div_pos (by exact_mod_cast hn) (sub_pos.mpr hαn)
  have hIq : eLpNorm (discreteRieszPotential α d0)
        (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α))) Measure.count =
      eLpNorm (discreteRieszPotentialENorm α d0)
        (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α))) Measure.count := by
    rw [eLpNorm_ofReal_count_eq_tsum hq_pos, eLpNorm_ofReal_count_eq_tsum hq_pos]; congr 1
    refine tsum_congr fun j ↦ ?_; congr 1
    rw [eNorm_eq_self, discreteRieszPotential_single_apply, discreteRieszPotentialENorm_single,
      ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (discreteRieszKernel_nonneg n α (0 - j))]
  exact ⟨hd0_l1, hIq ▸ not_eLpNorm_discreteRieszPotentialENorm_single_one_lt_top hn hαn⟩

end Papers.arxiv_2407_15262
