module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Abbe, Colin Sandon, Vladyslav
   Shashkov, Maryna Viazovska, "Polynomial Freiman-Ruzsa, Reed-Muller codes and Shannon
   capacity", arXiv:2411.13493 (v1), https://arxiv.org/abs/2411.13493. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.EntropicDirectionalPFR
public import Papers.arxiv_2411_13493.BitDecodingAlgorithm
public import Papers.arxiv_2411_13493.LayerMonotonicity
public import Papers.arxiv_2411_13493.LayerPolarization
public import Papers.arxiv_2411_13493.MartingalePolarization

/-!
# Main Theorems: Layer Polarization, Sub-Exponential Decay, and Weak Capacity of Reed–Muller Codes

Combines the layer polarization inequality (`LayerPolarization`), layer monotonicity
(`LayerMonotonicity`), martingale drift decay (`MartingalePolarization`), binomial threshold
asymptotics (`BinomialAsymptotics`), and list-to-bit decoding (`ListDecoding`,
`BitDecodingAlgorithm`) to establish all three parts of Theorem 3.1,
Corollary `\label{list}`, Corollary 6.29, weak Shannon capacity of Reed–Muller codes on binary
symmetric channels, and the Section 7 directional entropic PFR connections from
`arXiv:2411.13493v1`.

## Main declarations

- `theorem_main_part1`: Theorem 3.1(1) (`main-2.tex:323`, repaired), the layer polarization
  inequality
  $a_{m+1, r+1} \le a_{m, r+1} + a_{m, r}
  - \frac{1}{140}\min(f_{m, r+1}, \binom{m}{r+1} - f_{m, r+1})$.
- `theorem_main_part2_of_limsup_lt`, `theorem_main_part2`: Theorem 3.1(2) (`main-2.tex:324`),
  sub-exponential decay $a_{m, r_m} \le 2^m 2^{-2 c_\varepsilon \sqrt{m}}$ below BSC capacity.
- `corollary_rm_list_decoding_nonasymp`, `corollary_rm_list_decoding`: Corollary `\label{list}`
  (`main-2.tex:1284-1286`), list decoding of $RM(m, \tilde{r}(m, \varepsilon, \omega))$ with list
  size $2^{a_{m, \tilde{r}} 2^{c(1 - \Delta_m)\sqrt{m}}}$ and containment probability
  $1 - 2^{-\Omega_m((1 - \Delta_m)\sqrt{m})}$.
- `reedMullerCode_bitErrorProbAt_eq_bitErrorProb`: coordinate symmetry of maximum-likelihood
  bit-error probability for `TauCeti.reedMullerCode (ZMod 2) r m` under pure translations.
- `theorem_main_part3`, `corollary_rm_weak_capacity`: Theorem 3.1(3) (`main-2.tex:325-327`) and
  Corollary 6.29 (`main-2.tex:1439-1442`), proving $P_{\mathrm{bit}}(RM(m, r_m), \delta) =
  2^{-\Omega_m(\sqrt{m})} \to 0$ whenever $\limsup \binom{m}{\le r_m} / 2^m < 1 - H(\delta)$.
- `corollary_rm_achievesWeakCapacity`: weak Shannon capacity (`AchievesWeakCapacity`) of the
  Reed–Muller code family at every target rate $R \in (0, 1)$.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2411_13493/ErrataCounterexamples.lean`:
- **Theorem 3.1(1) (`main-2.tex:323`)**: the compiled preprint writes $\binom{m}{r} - f_{m, r+1}$
  instead of $\binom{m}{r+1} - f_{m, r+1}$ inside the minimum. `theorem_main_part1` formalizes
  the repaired bound; `erratum_thm31_part1_counterexample` refutes the printed bound at
  $(m, r, \delta) = (2, 1, 3/8) \in \mathbb{N} \times \mathbb{N} \times [0, 1/2)$.
- **Corollary 6.29 (`main-2.tex:1439-1442`)**: deduced from the repaired list-to-bit decoding
  bound by choosing an auxiliary BSC parameter $\delta' \in (\delta, 1/2)$ with
  $\limsup \binom{m}{\le r_m} / 2^m < 1 - H(\delta')$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology
open Filter ProbabilityTheory

namespace Papers.arxiv_2411_13493

/-! ### 1. Binary entropy bounds, layer polarization, and sub-exponential decay -/

section MainPartsOneTwo

/-- Base-2 binary entropy `binEntBase2 δ` is nonnegative for all `δ ∈ [0, 1]`. -/
theorem binEntBase2_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : 0 ≤ binEntBase2 δ := by
  rw [← pmfEntropyBase_bernoulliZMod2 δ h0 h1]
  exact InformationTheory.pmfEntropyBase_nonneg 2 _

/-- Base-2 binary entropy `binEntBase2 δ` is strictly less than `1` for `δ ∈ [0, 1/2)`. -/
theorem binEntBase2_lt_one_of_lt_half {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1 / 2) :
    binEntBase2 δ < 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [← pmfEntropyBase_bernoulliZMod2 δ h0 (by linarith), InformationTheory.pmfEntropyBase_def,
    Nat.cast_ofNat, div_lt_one hlog2]
  have hle : InformationTheory.pmfShannonEntropyReal (bernoulliZMod2 δ h0 (by linarith)) ≤
      Real.log (Fintype.card (ZMod 2)) :=
    InformationTheory.pmfShannonEntropyReal_le_log_card _
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hunif : bernoulliZMod2 δ h0 (by linarith) = PMF.uniformFintype (ZMod 2) :=
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).1 heq
  have hval := congrArg (fun p : PMF (ZMod 2) ↦ (p 1).toReal) hunif
  simp [PMF.uniformFintype_apply, ZMod.card, ENNReal.toReal_ofReal h0] at hval
  linarith

/-- Continuity of `binEntBase2` on `ℝ`. -/
theorem continuous_binEntBase2 : Continuous binEntBase2 := by
  have heq : binEntBase2 = fun δ ↦ (Real.negMulLog δ + Real.negMulLog (1 - δ)) / Real.log 2 :=
    funext fun δ ↦ by
      rw [binEntBase2_eq_binEntropy_div_log_two,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [heq]
  exact (Real.continuous_negMulLog.add
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).div_const _

/-- Repaired layer polarization inequality for Reed–Muller cumulative layer entropies: for all
`m r : ℕ` and `δ ∈ [0, 1]`,
$$a_{m+1, r+1} \le a_{m, r+1} + a_{m, r}
  - \frac{1}{140}\min\Bigl(f_{m, r+1},\, \binom{m}{r+1} - f_{m, r+1}\Bigr).$$ -/
theorem theorem_main_part1 (m r : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerCumEntropy (m + 1) ((r + 1 : ℕ) : ℤ) δ h0 h1 ≤
      rmLayerCumEntropy m ((r + 1 : ℕ) : ℤ) δ h0 h1 +
        rmLayerCumEntropy m (r : ℤ) δ h0 h1 -
        (1 / 140 : ℝ) *
          min (rmLayerEntropy m (r + 1) δ h0 h1)
            ((Nat.choose m (r + 1) : ℝ) - rmLayerEntropy m (r + 1) δ h0 h1) := by
  refine (layer_polarization_ineq m (r + 1) δ h0 h1).trans_eq ?_
  push_cast
  ring_nf

/-- Sub-exponential decay of Reed–Muller cumulative layer entropy below BSC capacity: for
`δ ∈ [0, 1/2)` and any degree sequence `r : ℕ → ℕ` with `r m ≤ m` and
`limsup (binomFracLE m (r m)) < 1 - H(δ)`, there exists `c > 0` such that eventually
$$a_{m, r_m} \le 2^m \cdot 2^{-2 c \sqrt{m}}.$$ -/
theorem theorem_main_part2_of_limsup_lt {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1 / 2)
    {r : ℕ → ℕ} (hr_le : ∀ m, r m ≤ m)
    (hlim : Filter.limsup (fun m : ℕ ↦ binomFracLE m (r m)) atTop < 1 - binEntBase2 δ) :
    ∃ c > 0, ∀ᶠ m : ℕ in atTop,
      rmLayerCumEntropy m (r m : ℤ) δ h0 (by linarith) ≤
        (2 : ℝ) ^ m * (2 : ℝ) ^ (-2 * c * Real.sqrt m) := by
  have hδ1 : δ ≤ 1 := by linarith
  refine polarizing_seq_entropy_bound
    (a := fun m k ↦ rmLayerCumEntropy m k δ h0 hδ1)
    (Hδ := binEntBase2 δ)
    (binEntBase2_nonneg h0 hδ1)
    (binEntBase2_lt_one_of_lt_half h0 h1)
    (fun m k ↦ rmLayerCumEntropy_bounds m k δ h0 hδ1)
    (fun m ↦ rmLayerCumEntropy_ge le_rfl δ h0 hδ1)
    (fun m k hk ↦ by
      have hm := layer_monotonicity m k hk δ h0 hδ1
      simpa only [layerAvg_def, rmLayerAvgEntropy_def, rmLayerCumEntropy_sub] using hm)
    (fun m k hk ↦ ?_)
    (fun m k ↦ rmLayerCumEntropy_weak_rec m k δ h0 hδ1)
    hr_le hlim
  have hsub := rmLayerCumEntropy_sub m k δ h0 hδ1
  have hpol := layer_polarization_ineq m k δ h0 hδ1
  rw [hsub] at hpol
  exact hpol

/-- Sub-exponential decay of Reed–Muller cumulative layer entropy at multiplicative gap `1 - ε`:
if `δ ∈ [0, 1/2)`, `0 ≤ r_m ≤ m`, and `limsup (binomFracLE m (r m)) = (1 - ε)(1 - H(δ))` for
some `ε > 0`, then there exists `c > 0` such that $a_{m, r_m} \le 2^m \cdot 2^{-2 c \sqrt{m}}$
for all sufficiently large `m`. -/
theorem theorem_main_part2 {δ ε : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1 / 2) (hε : 0 < ε)
    {r : ℕ → ℕ} (hr_le : ∀ m, r m ≤ m)
    (hlim : Filter.limsup (fun m : ℕ ↦ binomFracLE m (r m)) atTop =
      (1 - ε) * (1 - binEntBase2 δ)) :
    ∃ c > 0, ∀ᶠ m : ℕ in atTop,
      rmLayerCumEntropy m (r m : ℤ) δ h0 (by linarith) ≤
        (2 : ℝ) ^ m * (2 : ℝ) ^ (-2 * c * Real.sqrt m) := by
  have hcap_pos : 0 < 1 - binEntBase2 δ := by
    linarith [binEntBase2_lt_one_of_lt_half h0 h1]
  have hlt : Filter.limsup (fun m : ℕ ↦ binomFracLE m (r m)) atTop < 1 - binEntBase2 δ := by
    rw [hlim]; nlinarith
  exact theorem_main_part2_of_limsup_lt h0 h1 hr_le hlt

end MainPartsOneTwo

/-! ### 2. Reed–Muller list decoding, coordinate symmetry, and weak capacity -/

section WeakCapacity

private lemma perm_comp_involutive {α β : Type*} (σ : Equiv.Perm α) (f : α → β) :
    (f ∘ σ) ∘ σ = f ∘ (σ * σ) := rfl

private lemma addRight_zmod2_involutive {m : ℕ} (a : Fin m → ZMod 2) :
    (Equiv.addRight a) * (Equiv.addRight a) = 1 := by
  ext x i
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.coe_addRight, Pi.add_apply,
    add_assoc, CharTwo.add_self_eq_zero, add_zero]

private lemma pmf_map_inj_apply {α β : Type*} (p : PMF α) {f : α → β}
    (hf : Function.Injective f) (a : α) : (p.map f) (f a) = p a := by
  rw [PMF.map_apply, tsum_eq_single a (fun b hb ↦ ite_eq_right fun h ↦ hb (hf h.symm))]
  simp

private lemma reedMullerCode_comp_addRight_mem {m : ℕ} {r : ℤ}
    (a : Fin m → ZMod 2) {f : (Fin m → ZMod 2) → ZMod 2}
    (hf : f ∈ TauCeti.reedMullerCode (ZMod 2) r m) :
    f ∘ Equiv.addRight a ∈ TauCeti.reedMullerCode (ZMod 2) r m := by
  have hact := TauCeti.aglFuncRep_mem_reedMullerCode (ZMod 2)
    (TauCeti.aglPureTranslation (F := ZMod 2) a) hf
  have heq : TauCeti.aglFuncRep (ZMod 2) m (TauCeti.aglPureTranslation (F := ZMod 2) a) f =
      f ∘ Equiv.addRight a := by
    ext x
    rw [TauCeti.aglFuncRep_apply, TauCeti.aglActVec_pureTranslation]
    rfl
  rwa [heq] at hact

private lemma uniformSubmodule_reedMullerCode_map_addRight (m : ℕ) (r : ℤ)
    (a : Fin m → ZMod 2) :
    (Additive.uniformSubgroupPMF (TauCeti.reedMullerCode (ZMod 2) r m).toAddSubgroup).map
      (fun f ↦ f ∘ Equiv.addRight a) =
      Additive.uniformSubgroupPMF (TauCeti.reedMullerCode (ZMod 2) r m).toAddSubgroup := by
  classical
  let C := TauCeti.reedMullerCode (ZMod 2) r m
  let φ : ((Fin m → ZMod 2) → ZMod 2) ≃ ((Fin m → ZMod 2) → ZMod 2) :=
    { toFun := fun f ↦ f ∘ Equiv.addRight a
      invFun := fun f ↦ f ∘ Equiv.addRight a
      left_inv := fun f ↦ by
        change (f ∘ Equiv.addRight a) ∘ Equiv.addRight a = f
        rw [perm_comp_involutive, addRight_zmod2_involutive]; rfl
      right_inv := fun f ↦ by
        change (f ∘ Equiv.addRight a) ∘ Equiv.addRight a = f
        rw [perm_comp_involutive, addRight_zmod2_involutive]; rfl }
  ext f
  have hmap : ((Additive.uniformSubgroupPMF C.toAddSubgroup).map φ) f =
      Additive.uniformSubgroupPMF C.toAddSubgroup (φ.symm f) := by
    rw [PMF.map_apply, tsum_eq_single (φ.symm f)]
    · simp
    · intro g hg
      rw [ite_eq_right]
      intro h; exact hg (φ.injective (h.symm.trans (φ.apply_symm_apply f).symm))
  change ((Additive.uniformSubgroupPMF C.toAddSubgroup).map φ) f =
    Additive.uniformSubgroupPMF C.toAddSubgroup f
  rw [hmap]
  by_cases hf : f ∈ C
  · have hφf : φ.symm f ∈ C := reedMullerCode_comp_addRight_mem a hf
    rw [Additive.uniformSubgroupPMF_apply_of_mem C.toAddSubgroup hφf,
      Additive.uniformSubgroupPMF_apply_of_mem C.toAddSubgroup hf]
  · have hφf : φ.symm f ∉ C := by
      intro hmem
      have hback : φ (φ.symm f) ∈ C := reedMullerCode_comp_addRight_mem a hmem
      rw [φ.apply_symm_apply] at hback
      exact hf hback
    rw [Additive.uniformSubgroupPMF_apply_of_notMem C.toAddSubgroup hφf,
      Additive.uniformSubgroupPMF_apply_of_notMem C.toAddSubgroup hf]

private lemma codeChannelJointPMF_reedMullerCode_map_addRight (m : ℕ) (r : ℤ)
    (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (a : Fin m → ZMod 2) :
    (codeChannelJointPMF (TauCeti.reedMullerCode (ZMod 2) r m) δ h0 h1).map
      (fun p ↦ (p.1 ∘ Equiv.addRight a, p.2 ∘ Equiv.addRight a)) =
      codeChannelJointPMF (TauCeti.reedMullerCode (ZMod 2) r m) δ h0 h1 := by
  let C := TauCeti.reedMullerCode (ZMod 2) r m
  let Ψ : ((Fin m → ZMod 2) → ZMod 2) → ((Fin m → ZMod 2) → ZMod 2) :=
    fun f ↦ f ∘ Equiv.addRight a
  have hΨ_inv : ∀ f, Ψ (Ψ f) = f := fun f ↦ by
    change (f ∘ Equiv.addRight a) ∘ Equiv.addRight a = f
    rw [perm_comp_involutive, addRight_zmod2_involutive]; rfl
  have hΨ_inj : Function.Injective Ψ := fun f g h ↦ by
    rw [← hΨ_inv f, ← hΨ_inv g, h]
  have hpair_inj : Function.Injective (fun p : ((Fin m → ZMod 2) → ZMod 2) ×
      ((Fin m → ZMod 2) → ZMod 2) ↦ (Ψ p.1, Ψ p.2)) :=
    fun _ _ h ↦ Prod.ext (hΨ_inj (Prod.mk.inj h).1) (hΨ_inj (Prod.mk.inj h).2)
  ext ⟨y1, y2⟩
  have hpre := pmf_map_inj_apply (codeChannelJointPMF C δ h0 h1) hpair_inj (Ψ y1, Ψ y2)
  dsimp only at hpre
  rw [hΨ_inv, hΨ_inv] at hpre
  rw [hpre, codeChannelJointPMF_apply, codeChannelJointPMF_apply]
  have hu := DFunLike.congr_fun (uniformSubmodule_reedMullerCode_map_addRight m r a) (Ψ y1)
  change (PMF.map Ψ (Additive.uniformSubgroupPMF C.toAddSubgroup)) (Ψ y1) =
    Additive.uniformSubgroupPMF C.toAddSubgroup (Ψ y1) at hu
  rw [pmf_map_inj_apply _ hΨ_inj] at hu
  have hb := DFunLike.congr_fun (bscNoisePMF_map_perm δ h0 h1 (Equiv.addRight a)) (Ψ (y1 + y2))
  change (PMF.map Ψ (bscNoisePMF (Fin m → ZMod 2) δ h0 h1)) (Ψ (y1 + y2)) =
    bscNoisePMF (Fin m → ZMod 2) δ h0 h1 (Ψ (y1 + y2)) at hb
  rw [pmf_map_inj_apply _ hΨ_inj] at hb
  have hlin : Ψ y1 + Ψ y2 = Ψ (y1 + y2) := rfl
  rw [← hu, hlin, ← hb]

private lemma condErrProb_map_equiv_right {α β γ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Fintype γ] (ρ : PMF (α × β)) (e : β ≃ γ) :
    condErrProb (ρ.map fun p ↦ (p.1, e p.2)) = condErrProb ρ := by
  classical
  rw [condErrProb_def, condErrProb_def, ← e.sum_comp]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hsnd : (ρ.map fun p ↦ (p.1, e p.2)).map Prod.snd = (ρ.map Prod.snd).map e := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  have hm_eq : ((ρ.map fun p ↦ (p.1, e p.2)).map Prod.snd) (e b) = (ρ.map Prod.snd) b := by
    rw [hsnd, PMF.map_apply, tsum_eq_single b]
    · simp
    · intro b' hb'; rw [ite_eq_right (fun h ↦ hb' (e.injective h.symm))]
  by_cases hb : (ρ.map Prod.snd) b ≠ 0
  · have heb : ((ρ.map fun p ↦ (p.1, e p.2)).map Prod.snd) (e b) ≠ 0 := by rwa [hm_eq]
    rw [dite_eq_left heb, dite_eq_left hb, hm_eq]
    congr 2
    ext a
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    have hfib : ∀ x : α,
        ((ρ.map fun p ↦ (p.1, e p.2)).fiberCond Prod.snd (e b) heb) (x, e b) =
        (ρ.fiberCond Prod.snd b hb) (x, b) := fun x ↦ by
      rw [PMF.fiberCond_apply, PMF.fiberCond_apply, hm_eq]
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.indicator_of_mem]
      congr 1
      rw [PMF.map_apply, tsum_eq_single (x, b)]
      · simp
      · rintro ⟨x', b'⟩ hne
        rw [ite_eq_right]
        intro h; simp only [Prod.mk.injEq] at h
        exact hne (Prod.ext h.1.symm (e.injective h.2.symm))
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single (e b), Finset.sum_eq_single b]
    · by_cases hax : a = x <;> simp [hax, hfib x]
    · intro b' _ hb'; simp [show (x, b') ∉ Prod.snd ⁻¹' {b} from hb', PMF.fiberCond_apply]
    · intro h; exact (h (Finset.mem_univ b)).elim
    · intro c _ hc; simp [show (x, c) ∉ Prod.snd ⁻¹' {e b} from hc, PMF.fiberCond_apply]
    · intro h; exact (h (Finset.mem_univ (e b))).elim
  · have heb : ¬ ((ρ.map fun p ↦ (p.1, e p.2)).map Prod.snd) (e b) ≠ 0 := by rwa [hm_eq]
    rw [dite_eq_right heb, dite_eq_right hb]

/-- Coordinate symmetry of maximum-likelihood bit-error probability for Reed–Muller codes:
$P_{\mathrm{bit}, j}(RM(m, r), \delta) = P_{\mathrm{bit}}(RM(m, r), \delta)$ for every coordinate
$j \in \mathbb{F}_2^m$. -/
theorem reedMullerCode_bitErrorProbAt_eq_bitErrorProb (m : ℕ) (r : ℤ)
    (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (j : Fin m → ZMod 2) :
    bitErrorProbAt (TauCeti.reedMullerCode (ZMod 2) r m) δ h0 h1 j =
      bitErrorProb (TauCeti.reedMullerCode (ZMod 2) r m) δ h0 h1 := by
  have hconst : ∀ i : Fin m → ZMod 2,
      bitErrorProbAt (TauCeti.reedMullerCode (ZMod 2) r m) δ h0 h1 i =
        bitErrorProbAt (TauCeti.reedMullerCode (ZMod 2) r m) δ h0 h1 0 := fun i ↦ by
    let e : ((Fin m → ZMod 2) → ZMod 2) ≃ ((Fin m → ZMod 2) → ZMod 2) :=
      { toFun := fun f ↦ f ∘ Equiv.addRight i
        invFun := fun f ↦ f ∘ Equiv.addRight i
        left_inv := fun f ↦ by
          change (f ∘ Equiv.addRight i) ∘ Equiv.addRight i = f
          rw [perm_comp_involutive, addRight_zmod2_involutive]; rfl
        right_inv := fun f ↦ by
          change (f ∘ Equiv.addRight i) ∘ Equiv.addRight i = f
          rw [perm_comp_involutive, addRight_zmod2_involutive]; rfl }
    have hmap : ((codeChannelJointPMF (TauCeti.reedMullerCode (ZMod 2) r m) δ h0 h1).map
        fun p ↦ (p.1 i, p.2)) =
        ((codeChannelJointPMF (TauCeti.reedMullerCode (ZMod 2) r m) δ h0 h1).map
          fun p ↦ (p.1 0, p.2)).map fun q ↦ (q.1, e q.2) := by
      conv_lhs => rw [← codeChannelJointPMF_reedMullerCode_map_addRight m r δ h0 h1 i]
      rw [PMF.map_comp, PMF.map_comp]
      congr 1
      funext p
      have hii : i + i = 0 := by ext k; exact CharTwo.add_self_eq_zero (i k)
      simp [e, hii]
    rw [bitErrorProbAt_def, bitErrorProbAt_def, hmap, condErrProb_map_equiv_right]
  rw [bitErrorProb_def, hconst j]
  symm
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hconst i).le) ?_
  exact Finset.le_sup' (f := bitErrorProbAt (TauCeti.reedMullerCode (ZMod 2) r m) δ h0 h1)
    (Finset.mem_univ (0 : Fin m → ZMod 2))

private lemma exists_aux_bsc_param_of_limsup_lt {δ : ℝ} (h1 : δ < 1 / 2)
    {L : ℝ} (hL : L < 1 - binEntBase2 δ) :
    ∃ δ' : ℝ, δ < δ' ∧ δ' < 1 / 2 ∧ L < 1 - binEntBase2 δ' := by
  have hcont : ContinuousAt (fun t ↦ 1 - binEntBase2 t) δ :=
    (continuous_const.sub continuous_binEntBase2).continuousAt
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont
    ((1 - binEntBase2 δ - L) / 2) (by linarith)
  set δ' := δ + min (η / 2) ((1 / 2 - δ) / 2)
  have hδδ' : δ < δ' := by
    have : 0 < min (η / 2) ((1 / 2 - δ) / 2) := lt_min (by linarith) (by linarith)
    dsimp [δ']; linarith
  have hδ' : δ' < 1 / 2 := by
    have : min (η / 2) ((1 / 2 - δ) / 2) ≤ (1 / 2 - δ) / 2 := min_le_right _ _
    dsimp [δ']; linarith
  have hdist : dist δ' δ < η := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    have : min (η / 2) ((1 / 2 - δ) / 2) ≤ η / 2 := min_le_left _ _
    dsimp [δ']; linarith
  have hball := hη hdist
  rw [Real.dist_eq, abs_sub_lt_iff] at hball
  exact ⟨δ', hδδ', hδ', by linarith⟩

/-- Non-asymptotic Reed–Muller list decoding: for any $m \ge 1$, $c > 0$, $\delta \in [0, 1/2)$,
$\varepsilon, \omega \in \mathbb{R}$, and $\Delta < 1$, letting
$\tilde{r} = \lfloor m / 2 + (C(\varepsilon) - \omega)\sqrt{m}\rfloor$, there exists a list
decoder $L$ for $RM(m, \tilde{r})$ returning subsets of $RM(m, \tilde{r})$ of cardinality at most
$2^{a_{m, \tilde{r}} \cdot 2^{c(1 - \Delta)\sqrt{m}}}$ that contain the transmitted codeword with
probability at least $(1 - 2^{-(c/2)(1 - \Delta)\sqrt{m}})^2$. -/
theorem corollary_rm_list_decoding_nonasymp {m : ℕ} (hm : 1 ≤ m) {c δ ε ω Δ : ℝ}
    (hc : 0 < c) (h0 : 0 ≤ δ) (h1 : δ < 1 / 2) (hΔ : Δ < 1) :
    let rTilde : ℤ := ⌊(m : ℝ) / 2 + (cStar (binEntBase2 δ) ε - ω) * Real.sqrt m⌋
    let C := TauCeti.reedMullerCode (ZMod 2) rTilde m
    ∃ L : ((Fin m → ZMod 2) → ZMod 2) → Finset ((Fin m → ZMod 2) → ZMod 2),
      (∀ y, ∀ x ∈ L y, x ∈ C) ∧
      (∀ y, ((L y).card : ℝ) ≤
        (2 : ℝ) ^ (rmLayerCumEntropy m rTilde δ h0 (by linarith) *
          (2 : ℝ) ^ (c * (1 - Δ) * Real.sqrt m))) ∧
      (1 - (2 : ℝ) ^ (-(c / 2) * (1 - Δ) * Real.sqrt m)) ^ 2 ≤
        ∑ p : ((Fin m → ZMod 2) → ZMod 2) × ((Fin m → ZMod 2) → ZMod 2),
          if p.1 ∈ L p.2 then (codeChannelJointPMF C δ h0 (by linarith) p).toReal else 0 := by
  intro rTilde C
  have hsq_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hexp_pos : 0 < c * (1 - Δ) * Real.sqrt m := mul_pos (mul_pos hc (by linarith)) hsq_pos
  have hcm_gt1 : (1 : ℝ) < (2 : ℝ) ^ (c * (1 - Δ) * Real.sqrt m) :=
    Real.one_lt_rpow one_lt_two hexp_pos
  obtain ⟨L, hLC, hLcard, hLprob⟩ := lemma_listdec C hcm_gt1 h0 h1
  refine ⟨L, hLC, fun y ↦ ?_, ?_⟩
  · refine (hLcard y).trans_eq ?_
    rw [codeCondEntropy_reedMullerCode, mul_comm]
  · refine (le_of_eq ?_).trans hLprob
    congr 2
    rw [Real.sqrt_eq_rpow ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring

/-- Asymptotic Reed–Muller list decoding: for any $c > 0$, $\delta \in (0, 1/2)$,
$\varepsilon \in (0, 1 - H(\delta))$, $\omega > 0$, and any bias sequence $\Delta : \mathbb{N} \to
\mathbb{R}$ bounded strictly below $1$ (in particular $\Delta_m = \varepsilon / 140$), there exists
$c' > 0$ such that for all sufficiently large $m$, $RM(m, \tilde{r}(m, \varepsilon, \omega))$
admits a list decoder of size at most $2^{a_{m, \tilde{r}} \cdot 2^{c(1 - \Delta_m)\sqrt{m}}}$
containing the transmitted codeword with probability at least
$1 - 2^{-c'(1 - \Delta_m)\sqrt{m}}$. -/
theorem corollary_rm_list_decoding {c δ ε ω : ℝ} {Δ : ℕ → ℝ}
    (hc : 0 < c) (h0 : 0 < δ) (h1 : δ < 1 / 2)
    (hΔ_ub : ∃ Δ₁ < 1, ∀ m, Δ m ≤ Δ₁) :
    ∃ c' > 0, ∀ᶠ m : ℕ in atTop,
      let rTilde : ℤ := ⌊(m : ℝ) / 2 + (cStar (binEntBase2 δ) ε - ω) * Real.sqrt m⌋
      let C := TauCeti.reedMullerCode (ZMod 2) rTilde m
      ∃ L : ((Fin m → ZMod 2) → ZMod 2) → Finset ((Fin m → ZMod 2) → ZMod 2),
        (∀ y, ∀ x ∈ L y, x ∈ C) ∧
        (∀ y, ((L y).card : ℝ) ≤
          (2 : ℝ) ^ (rmLayerCumEntropy m rTilde δ h0.le (by linarith) *
            (2 : ℝ) ^ (c * (1 - Δ m) * Real.sqrt m))) ∧
        1 - (2 : ℝ) ^ (-c' * (1 - Δ m) * Real.sqrt m) ≤
          ∑ p : ((Fin m → ZMod 2) → ZMod 2) × ((Fin m → ZMod 2) → ZMod 2),
            if p.1 ∈ L p.2 then (codeChannelJointPMF C δ h0.le (by linarith) p).toReal else 0 := by
  obtain ⟨Δ₁, hΔ₁_lt, hΔ₁⟩ := hΔ_ub
  have h1m_pos : 0 < 1 - Δ₁ := by linarith
  refine ⟨c / 4, by positivity, ?_⟩
  have hsq_top : Filter.Tendsto (fun m : ℕ ↦ Real.sqrt m) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    hsq_top.eventually (eventually_ge_atTop (4 / (c * (1 - Δ₁))))] with m hm1 hsq
  have hΔm_lt : Δ m < 1 := (hΔ₁ m).trans_lt hΔ₁_lt
  obtain ⟨L, hLC, hLcard, hLprob⟩ :=
    corollary_rm_list_decoding_nonasymp (ε := ε) (ω := ω) hm1 hc h0.le h1 hΔm_lt
  refine ⟨L, hLC, hLcard, le_trans ?_ hLprob⟩
  set u : ℝ := (2 : ℝ) ^ (-(c / 2) * (1 - Δ m) * Real.sqrt m)
  have hu_sq : 1 - 2 * u ≤ (1 - u) ^ 2 := by nlinarith [sq_nonneg u]
  have h1_le : 1 ≤ (c / 4) * (1 - Δ m) * Real.sqrt m := by
    have h1 : 4 ≤ c * (1 - Δ₁) * Real.sqrt m := by
      have := (div_le_iff₀ (by positivity : 0 < c * (1 - Δ₁))).mp hsq; linarith
    have h2 : c * (1 - Δ₁) * Real.sqrt m ≤ c * (1 - Δ m) * Real.sqrt m := by
      have : 1 - Δ₁ ≤ 1 - Δ m := by linarith [hΔ₁ m]
      gcongr
    linarith
  have h2u_le : 2 * u ≤ (2 : ℝ) ^ (-(c / 4) * (1 - Δ m) * Real.sqrt m) := by
    calc 2 * u = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(c / 2) * (1 - Δ m) * Real.sqrt m) := by
            rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 + (-(c / 2) * (1 - Δ m) * Real.sqrt m)) :=
            (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ ≤ (2 : ℝ) ^ (-(c / 4) * (1 - Δ m) * Real.sqrt m) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  linarith

/-- Exponential bit-error decay for Reed–Muller codes below BSC capacity:
for any BSC parameter $\delta \in [0, 1/2)$ and any degree sequence $0 \le r_m \le m$ satisfying
$\limsup_{m \to \infty} \binom{m}{\le r_m} / 2^m < 1 - H(\delta)$, the bit-error probability of
$RM(m, r_m)$ satisfies
$$P_{\mathrm{bit}}(RM(m, r_m), \delta) = 2^{-\Omega_m(\sqrt{m})},$$
and in particular $P_{\mathrm{bit}}(RM(m, r_m), \delta) \to 0$ as $m \to \infty$. -/
theorem theorem_main_part3 {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1 / 2)
    {r : ℕ → ℕ} (hr_le : ∀ m, r m ≤ m)
    (hlim : Filter.limsup (fun m : ℕ ↦ binomFracLE m (r m)) atTop < 1 - binEntBase2 δ) :
    (∃ c > 0, ∀ᶠ m : ℕ in atTop,
      bitErrorProb (TauCeti.reedMullerCode (ZMod 2) (r m : ℤ) m) δ h0 (by linarith) ≤
        (2 : ℝ) ^ (-c * Real.sqrt m)) ∧
    Filter.Tendsto
      (fun m : ℕ ↦ bitErrorProb (TauCeti.reedMullerCode (ZMod 2) (r m : ℤ) m) δ h0 (by linarith))
      atTop (𝓝 0) := by
  obtain ⟨δ', hδδ', hδ', hlim'⟩ := exists_aux_bsc_param_of_limsup_lt h1 hlim
  have hδ'0 : 0 ≤ δ' := by linarith
  have hδ'1 : δ' ≤ 1 := by linarith
  obtain ⟨c₂, hc₂_pos, hev_ent⟩ := theorem_main_part2_of_limsup_lt hδ'0 hδ' hr_le hlim'
  obtain ⟨K, hK_pos, hK⟩ := bitErrorProb_le_const_mul_rpow_one_third h0 hδδ' hδ'
  have hsqrt_tendsto : Filter.Tendsto (fun m : ℕ ↦ Real.sqrt m) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hev_K : ∀ᶠ m : ℕ in atTop, K ≤ (2 : ℝ) ^ ((c₂ / 3) * Real.sqrt m) := by
    have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hc3_pos : 0 < c₂ / 3 := by positivity
    filter_upwards [(hsqrt_tendsto.const_mul_atTop hc3_pos).eventually
      (eventually_ge_atTop (Real.log K / Real.log 2))] with m hm
    have h1 : Real.log K ≤ (c₂ / 3) * Real.sqrt m * Real.log 2 :=
      (div_le_iff₀ hlog_pos).mp hm
    calc K = Real.exp (Real.log K) := (Real.exp_log hK_pos).symm
      _ ≤ Real.exp ((c₂ / 3) * Real.sqrt m * Real.log 2) := Real.exp_le_exp.mpr h1
      _ = (2 : ℝ) ^ ((c₂ / 3) * Real.sqrt m) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have hev_bound : ∀ᶠ m : ℕ in atTop,
      bitErrorProb (TauCeti.reedMullerCode (ZMod 2) (r m : ℤ) m) δ h0 (by linarith) ≤
        (2 : ℝ) ^ (-(c₂ / 3) * Real.sqrt m) := by
    filter_upwards [hev_ent, hev_K] with m hm_ent hm_K
    let C := TauCeti.reedMullerCode (ZMod 2) (r m : ℤ) m
    have hnorm : normCodeCondEnt C δ' hδ'0 hδ'1 ≤ (2 : ℝ) ^ (-2 * c₂ * Real.sqrt m) := by
      rw [normCodeCondEnt_def, codeCondEntropy_reedMullerCode, Fintype.card_pi,
        Finset.prod_const, Finset.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [div_le_iff₀ h2m]
      linarith
    have hbit := hK C (reedMullerCode_bitErrorProbAt_eq_bitErrorProb m (r m : ℤ) δ h0 (by linarith))
    have hpow : (normCodeCondEnt C δ' hδ'0 hδ'1) ^ ((1 : ℝ) / 3) ≤
        (2 : ℝ) ^ (-(2 * c₂ / 3) * Real.sqrt m) := by
      calc (normCodeCondEnt C δ' hδ'0 hδ'1) ^ ((1 : ℝ) / 3)
          ≤ ((2 : ℝ) ^ (-2 * c₂ * Real.sqrt m)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (normCodeCondEnt_nonneg C δ' hδ'0 hδ'1) hnorm (by norm_num)
        _ = (2 : ℝ) ^ ((-2 * c₂ * Real.sqrt m) * ((1 : ℝ) / 3)) :=
            (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
        _ = (2 : ℝ) ^ (-(2 * c₂ / 3) * Real.sqrt m) := by congr 1; ring
    have hmul : K * (2 : ℝ) ^ (-(2 * c₂ / 3) * Real.sqrt m) ≤
        (2 : ℝ) ^ (-(c₂ / 3) * Real.sqrt m) := by
      calc K * (2 : ℝ) ^ (-(2 * c₂ / 3) * Real.sqrt m)
          ≤ (2 : ℝ) ^ ((c₂ / 3) * Real.sqrt m) * (2 : ℝ) ^ (-(2 * c₂ / 3) * Real.sqrt m) :=
            mul_le_mul_of_nonneg_right hm_K (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ ((c₂ / 3) * Real.sqrt m + -(2 * c₂ / 3) * Real.sqrt m) :=
            (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
        _ = (2 : ℝ) ^ (-(c₂ / 3) * Real.sqrt m) := by congr 1; ring
    exact hbit.trans ((mul_le_mul_of_nonneg_left hpow hK_pos.le).trans hmul)
  refine ⟨⟨c₂ / 3, by positivity, hev_bound⟩, ?_⟩
  have hdecay : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(c₂ / 3) * Real.sqrt m)) atTop (𝓝 0) := by
    have hc3 : 0 < c₂ / 3 := by positivity
    have hneg : Filter.Tendsto (fun m : ℕ ↦ -(c₂ / 3) * Real.sqrt m) atTop atBot := by
      simpa [Function.comp_def, neg_mul] using
        Filter.tendsto_neg_atTop_atBot.comp (hsqrt_tendsto.const_mul_atTop hc3)
    have hrpow : Filter.Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ x) atBot (𝓝 0) := by
      simpa [Function.comp_def, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm] using
        Real.tendsto_exp_atBot.comp
          (Filter.tendsto_id.atBot_mul_const (Real.log_pos one_lt_two))
    exact hrpow.comp hneg
  exact squeeze_zero' (Eventually.of_forall fun m ↦ bitErrorProb_nonneg _ δ h0 (by linarith))
    hev_bound hdecay

/-- Reed–Muller weak BSC capacity corollary: alias of `theorem_main_part3` providing
exponentially decaying bit-error probability below capacity. -/
theorem corollary_rm_weak_capacity {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1 / 2)
    {r : ℕ → ℕ} (hr_le : ∀ m, r m ≤ m)
    (hlim : Filter.limsup (fun m : ℕ ↦ binomFracLE m (r m)) atTop < 1 - binEntBase2 δ) :
    (∃ c > 0, ∀ᶠ m : ℕ in atTop,
      bitErrorProb (TauCeti.reedMullerCode (ZMod 2) (r m : ℤ) m) δ h0 (by linarith) ≤
        (2 : ℝ) ^ (-c * Real.sqrt m)) ∧
    Filter.Tendsto
      (fun m : ℕ ↦ bitErrorProb (TauCeti.reedMullerCode (ZMod 2) (r m : ℤ) m) δ h0 (by linarith))
      atTop (𝓝 0) :=
  theorem_main_part3 h0 h1 hr_le hlim

private lemma finrank_reedMullerCode_zmod2 (m : ℕ) (r : ℤ) :
    Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) r m) = binomSumLE m r := by
  rw [TauCeti.finrank_reedMullerCode, ZMod.card, binomSumLE_def]
  have hbij : ((TauCeti.reducedExponents 2 m).filter fun i ↦ (∑ j, i j : ℤ) ≤ r).card =
      ((Finset.univ : Finset (Finset (Fin m))).filter fun S ↦ (S.card : ℤ) ≤ r).card := by
    refine Finset.card_bij (fun i _ ↦ Finset.univ.filter fun j ↦ i j = 1) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hred, hle⟩
      rw [← Nat.cast_sum] at hle
      have hcard : (Finset.univ.filter fun j ↦ i j = 1).card = ∑ j, i j := by
        rw [Finset.card_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hlt := TauCeti.mem_reducedExponents_iff.mp hred j
        interval_cases (i j) <;> simp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      ext j
      have h1 := TauCeti.mem_reducedExponents_iff.mp (Finset.mem_filter.mp hi₁).1 j
      have h2 := TauCeti.mem_reducedExponents_iff.mp (Finset.mem_filter.mp hi₂).1 j
      have hm : j ∈ Finset.univ.filter (fun k ↦ i₁ k = 1) ↔
          j ∈ Finset.univ.filter (fun k ↦ i₂ k = 1) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      interval_cases h1v : i₁ j <;> interval_cases h2v : i₂ j <;> simp_all
    · intro S hS
      refine ⟨fun j ↦ if j ∈ S then 1 else 0, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · exact TauCeti.mem_reducedExponents_iff.mpr fun j ↦ by split_ifs <;> decide
      · rw [← Nat.cast_sum]; simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
        have hle := (Finset.mem_filter.mp hS).2; omega
      · ext j; simp
  rw [hbij, Finset.card_eq_sum_card_fiberwise (f := Finset.card)
    (t := (Finset.range (m + 1)).filter (fun k : ℕ ↦ (k : ℤ) ≤ r))
    (fun S hS ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)),
       (Finset.mem_filter.mp hS).2⟩)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : (k : ℤ) ≤ r := (Finset.mem_filter.mp hk).2
  rw [show ((Finset.univ : Finset (Finset (Fin m))).filter
      (fun S ↦ (S.card : ℤ) ≤ r)).filter (fun S ↦ S.card = k) =
      Finset.powersetCard k Finset.univ by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hkr, h⟩⟩,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Canonical threshold degree sequence $r_m(R) = \min(m, \lfloor m/2 + \Phi^{-1}(R)/2 \sqrt{m}
\rfloor_+)$ achieving asymptotic rate `R` for Reed–Muller codes. -/
def rmRateSeq (R : ℝ) (m : ℕ) : ℕ :=
  min m ⌊(m : ℝ) / 2 + stdNormalQuantile R / 2 * Real.sqrt m⌋.toNat

/-- **Weak Shannon capacity of Reed–Muller codes**: for every target rate $R \in (0, 1)$, the
Reed–Muller code family $\{RM(m, r_m(R))\}_{m \in \mathbb{N}}$ achieves BSC capacity in the weak
sense (`AchievesWeakCapacity`). -/
theorem corollary_rm_achievesWeakCapacity {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    AchievesWeakCapacity
      (fun m : ℕ ↦ TauCeti.reedMullerCode (ZMod 2) (rmRateSeq R m : ℤ) m) R := by
  have hr_le : ∀ m : ℕ, rmRateSeq R m ≤ m := fun m ↦ min_le_left m _
  have hev_eq : ∀ᶠ m : ℕ in atTop,
      (rmRateSeq R m : ℤ) = ⌊(m : ℝ) / 2 + stdNormalQuantile R / 2 * Real.sqrt m⌋ := by
    have hsqrt := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1,
      hsqrt.eventually (eventually_ge_atTop (2 * |stdNormalQuantile R / 2| + 2))] with m hm1 hsq
    dsimp only [Function.comp_apply] at hsq
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hm_pos : (0 : ℝ) < m := by linarith
    have hsq_nn : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
    have hsq_sq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm_pos.le
    have hprod : |stdNormalQuantile R / 2| * Real.sqrt m ≤ (m : ℝ) / 2 := by
      have h1 : |stdNormalQuantile R / 2| ≤ Real.sqrt m / 2 := by linarith
      nlinarith
    have hnonneg : (0 : ℤ) ≤ ⌊(m : ℝ) / 2 + stdNormalQuantile R / 2 * Real.sqrt m⌋ := by
      refine Int.le_floor.mpr ?_
      push_cast
      nlinarith [neg_abs_le (stdNormalQuantile R / 2)]
    have hle_m : ⌊(m : ℝ) / 2 + stdNormalQuantile R / 2 * Real.sqrt m⌋ ≤ (m : ℤ) := by
      refine Int.floor_le_iff.mpr ?_
      push_cast
      nlinarith [le_abs_self (stdNormalQuantile R / 2)]
    have htoNat : ⌊(m : ℝ) / 2 + stdNormalQuantile R / 2 * Real.sqrt m⌋.toNat ≤ m :=
      Int.ofNat_le.mp ((Int.toNat_of_nonneg hnonneg).symm ▸ hle_m)
    simp only [rmRateSeq, Nat.min_eq_right htoNat, Int.toNat_of_nonneg hnonneg]
  have hrate_tendsto : Filter.Tendsto
      (fun m : ℕ ↦ codeRate (TauCeti.reedMullerCode (ZMod 2) (rmRateSeq R m : ℤ) m))
      atTop (𝓝 R) := by
    have hbinom := tendsto_binomFracLE_floor (stdNormalQuantile R / 2)
    have hcdf : cdf (gaussianReal 0 1) (2 * (stdNormalQuantile R / 2)) = R := by
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact cdf_gaussianReal_stdNormalQuantile hR0 hR1
    rw [hcdf] at hbinom
    refine hbinom.congr' ?_
    filter_upwards [hev_eq] with m hm
    rw [binomFracLE_def, hm, codeRate_def, finrank_reedMullerCode_zmod2,
      Fintype.card_pi, Finset.prod_const, Finset.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  rw [achievesWeakCapacity_def]
  refine ⟨hrate_tendsto, fun δ h0 h1 hcap ↦ ?_⟩
  have hbinom_tendsto : Filter.Tendsto
      (fun m : ℕ ↦ binomFracLE m (rmRateSeq R m)) atTop (𝓝 R) := by
    refine hrate_tendsto.congr fun m ↦ ?_
    rw [codeRate_def, finrank_reedMullerCode_zmod2,
      Fintype.card_pi, Finset.prod_const, Finset.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
      binomFracLE_def]
  have hlim : Filter.limsup (fun m : ℕ ↦ binomFracLE m (rmRateSeq R m)) atTop <
      1 - binEntBase2 δ := by
    rw [hbinom_tendsto.limsup_eq]
    linarith
  exact (theorem_main_part3 h0 h1 hr_le hlim).2

end WeakCapacity

/-! ### 3. Directional entropic PFR orthogonal-complement identity and large-constant bound -/

section SectionSeven

/-- Orthogonal-complement entropy identity for any subspace $\mathcal{G} \le \mathbb{F}_2^m$ and
any random variable $X$ on $\mathbb{F}_2^m$. -/
theorem section7_orthComplement_entropy_identity {m : ℕ}
    (G : Submodule (ZMod 2) (Fin m → ZMod 2)) (μ : PMF (Fin m → ZMod 2))
    [Fintype (Additive.orthComplementZModTwo G)] :
    InformationTheory.pmfEntropyBase 2
        (Additive.pmfConvAdd (Additive.uniformSubgroupPMF G.toAddSubgroup) μ) -
      InformationTheory.pmfEntropyBase 2 (Additive.uniformSubgroupPMF G.toAddSubgroup) =
      InformationTheory.pmfEntropyBase 2 (μ.map (Additive.orthProjZModTwo G)) := by
  convert Additive.pmfEntropyBase_two_convAdd_uniformSubmodule_orthComplement G μ

/-- Unconditional directional entropic PFR bound for all $c_1 \ge 11$, reducing
`Additive.EntropicDirectionalPFRConjecture` to the small-parameter regime $c_1 \in (0, 11)$. -/
theorem section7_directional_pfr_of_ge_eleven {c₁ : ℝ} (hc₁ : 11 ≤ c₁) {m : ℕ}
    (μ : PMF (Fin m → ZMod 2)) :
    ∃ G : Submodule (ZMod 2) (Fin m → ZMod 2),
      (Module.finrank (ZMod 2) G : ℝ) ≤ 13 * InformationTheory.pmfEntropyBase 2 μ ∧
      InformationTheory.pmfEntropyBase 2
          (Additive.pmfConvAdd (Additive.uniformSubgroupPMF G.toAddSubgroup) μ) -
        InformationTheory.pmfEntropyBase 2 (Additive.uniformSubgroupPMF G.toAddSubgroup) ≤
        (1 + c₁) * (InformationTheory.pmfEntropyBase 2 (Additive.pmfConvAdd μ μ) -
          InformationTheory.pmfEntropyBase 2 μ) :=
  Additive.entropic_directional_pfr_of_ge_eleven hc₁ μ

end SectionSeven

end Papers.arxiv_2411_13493

end
