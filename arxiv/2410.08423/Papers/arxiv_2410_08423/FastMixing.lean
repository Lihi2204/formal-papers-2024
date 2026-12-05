module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngwoo Kwon, Qian Qin, Guanyang Wang,
   Yuchen Wei, "A phase transition in sampling from Restricted Boltzmann Machines",
   arXiv:2410.08423, https://arxiv.org/abs/2410.08423, DOI: https://doi.org/10.1214/25-aap2265.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2410_08423.DynamicSystem
public import Papers.arxiv_2410_08423.RBMAndHoeffding
import PaperLib.Probability.Coupling.DoeblinMinorization
import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Kernel.Composition.Power
/-!
# Fast Mixing Above the Critical Parameter

Fast-mixing regime `c > c_⋆` (`Section 3` and `Appendix B.1`) of `arXiv:2410.08423` under standard
Lean axioms.
-/
public section
namespace Papers.arxiv_2410_08423
open Asymptotics Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
/-! ### 1. Random mapping representation and synchronous monotone coupling -/
/-- Random mapping `f_{c,n}(x; u) = n⁻¹ ∑_{i=1}^n 1_{[0, m_c(x)]}(u_i)` on `Ω_n`. -/
noncomputable def fcn (c : ℝ) (n : ℕ) (x : OmegaState n) (u : Fin n → ℝ) : OmegaState n :=
  ⟨(n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Icc (0 : ℝ) (dynMap c x)).indicator 1 (u i), by
    classical
    let s := Finset.univ.filter fun i : Fin n ↦ u i ∈ Set.Icc (0 : ℝ) (dynMap c x)
    refine mem_omegaFinset.mpr ⟨s.card, s.card_le_univ.trans_eq (Fintype.card_fin n), ?_⟩
    rw [show (∑ i : Fin n, (Set.Icc (0 : ℝ) (dynMap c x)).indicator (1 : ℝ → ℝ) (u i)) =
      (s.card : ℝ) by simp [Set.indicator_apply, s], div_eq_inv_mul]⟩
@[simp, grind =] lemma coe_fcn (c : ℝ) (n : ℕ) (x : OmegaState n) (u : Fin n → ℝ) :
    ((fcn c n x u : OmegaState n) : ℝ) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Icc (0 : ℝ) (dynMap c x)).indicator 1 (u i) := (rfl)
/-- Measurability of the random mapping `u ↦ fcn c n x u`. -/
@[fun_prop] theorem measurable_fcn (c : ℝ) (n : ℕ) (x : OmegaState n) : Measurable (fcn c n x) :=
  Measurable.subtype_mk <| measurable_const.mul <| Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.indicator measurableSet_Icc).comp (measurable_pi_apply i)
/-- Standard product `Uni(0, 1)^n` probability measure on `Fin n → ℝ`. -/
noncomputable def uniVecMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Icc (0 : ℝ) 1)
lemma uniVecMeasure_def (n : ℕ) :
    uniVecMeasure n = Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Icc (0 : ℝ) 1) := (rfl)
/-- `uniVecMeasure n` is a probability measure on `Fin n → ℝ`. -/
instance instIsProbabilityMeasureUniVecMeasure (n : ℕ) :
    IsProbabilityMeasure (uniVecMeasure n) := ⟨by
  rw [uniVecMeasure_def, show (Set.univ : Set (Fin n → ℝ)) = Set.univ.pi fun _ ↦ Set.univ by
    ext; simp, Measure.pi_pi]; simp⟩
private lemma measure_eq_of_real_singleton_fin {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : α, μ.real {x} = ν.real {x}) : μ = ν := by
  ext s -; classical
  let _ := Fintype.ofFinite α
  rw [← s.coe_toFinset, ← ofReal_measureReal, ← ofReal_measureReal,
    ← sum_measureReal_singleton, ← sum_measureReal_singleton]; simp_rw [h]
/-- Under `U ~ uniVecMeasure n` (`n > 0`), `fcn c n x U` has law `gibbsKernel c n x`. -/
theorem map_fcn_uniVecMeasure {n : ℕ} (hn : 0 < n) (c : ℝ) (x : OmegaState n) :
    (uniVecMeasure n).map (fcn c n x) = gibbsKernel c n x := by
  classical
  have _ : IsProbabilityMeasure ((uniVecMeasure n).map (fcn c n x)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fcn c n x).aemeasurable).mpr inferInstance
  refine measure_eq_of_real_singleton_fin fun y ↦ ?_
  obtain ⟨j, rfl⟩ := ofFinGrid_surjective n y
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set p := dynMap c x; let μ₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (dynMap_mem_Ioo c x)
  let A : Set ℝ := Set.Icc (0 : ℝ) p
  have hμA : μ₁ A = ENNReal.ofReal p := by
    rw [Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right hp_mem.2), Real.volume_Icc, sub_zero]
  have hμAc : μ₁ Aᶜ = ENNReal.ofReal (1 - p) := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, show Aᶜ ∩ Set.Icc 0 1 = Set.Ioc p 1 from
      Set.ext fun u ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨not_le.mp fun h ↦ h1 ⟨h2.1, h⟩, h2.2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1.not_ge h.2, hp_mem.1.trans h1.le, h2⟩⟩, Real.volume_Ioc]
  let cyl (S : Finset (Fin n)) : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ if i ∈ S then A else Aᶜ
  let Su (u : Fin n → ℝ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ u i ∈ A
  have hmem_cyl {u : Fin n → ℝ} {S : Finset (Fin n)} : u ∈ cyl S ↔ S = Su u := by
    simp only [cyl, Set.mem_univ_pi, Su, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun h i ↦ ⟨fun hiS ↦ by simpa [hiS] using h i,
        fun hiu ↦ by by_contra hiS; exact (by simpa [hiS] using h i : u i ∉ A) hiu⟩,
      fun h i ↦ by by_cases hiS : i ∈ S <;> simp [hiS, ← h i]⟩
  have hcyl_meas (S : Finset (Fin n)) : MeasurableSet (cyl S) := MeasurableSet.univ_pi fun i ↦
    by split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Icc.compl]
  have hcyl_disj : Pairwise (Disjoint on cyl) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne ((hmem_cyl.mp h1).trans (hmem_cyl.mp h2).symm)
  have hpre : fcn c n x ⁻¹' {ofFinGrid n j} =
      ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (j : ℕ), cyl S := by
    ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, coe_fcn,
      coe_ofFinGrid, Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    change (n : ℝ)⁻¹ * (∑ i : Fin n, A.indicator (1 : ℝ → ℝ) (u i)) = (j : ℝ) / (n : ℝ) ↔ _
    rw [show (∑ i : Fin n, A.indicator (1 : ℝ → ℝ) (u i)) = (Su u).card by
      simp [Set.indicator_apply, Su], ← div_eq_inv_mul, div_left_inj₀ hn0, Nat.cast_inj]
    exact ⟨fun hj ↦ ⟨Su u, hj, hmem_cyl.mpr rfl⟩,
      fun ⟨S, hj, huS⟩ ↦ by rw [← hmem_cyl.mp huS, hj]⟩
  have hcyl_prob (S : Finset (Fin n)) :
      uniVecMeasure n (cyl S) = ENNReal.ofReal (p ^ S.card * (1 - p) ^ (n - S.card)) := by
    rw [uniVecMeasure_def, Measure.pi_pi]
    change (∏ i : Fin n, μ₁ (if i ∈ S then A else Aᶜ)) = _
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
    have hf1 : (Finset.univ.filter (· ∈ S)) = S := by ext i; simp
    rw [Finset.prod_congr rfl (g := fun _ ↦ μ₁ A) (fun _ hi ↦ by
        simp [(Finset.mem_filter.mp hi).2]), Finset.prod_const, hf1, hμA,
      Finset.prod_congr rfl (g := fun _ ↦ μ₁ Aᶜ) (fun _ hi ↦ by
        simp [(Finset.mem_filter.mp hi).2]), Finset.prod_const,
      show (Finset.univ.filter fun i ↦ ¬ i ∈ S).card = n - S.card by
        rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Fintype.card_fin, hf1], hμAc,
      ← ENNReal.ofReal_pow hp_mem.1, ← ENNReal.ofReal_pow (sub_nonneg.mpr hp_mem.2),
      ← ENNReal.ofReal_mul (pow_nonneg hp_mem.1 _)]
  rw [gibbsKernel_real_singleton hn, Measure.real,
    Measure.map_apply (measurable_fcn c n x) (measurableSet_singleton _), hpre,
    measure_biUnion_finset (fun _ _ _ _ hne ↦ hcyl_disj hne) (fun S _ ↦ hcyl_meas S),
    Finset.sum_congr rfl (g := fun _ ↦ ENNReal.ofReal (p ^ (j : ℕ) * (1 - p) ^ (n - (j : ℕ))))
      (fun S hS ↦ by rw [hcyl_prob S, (Finset.mem_powersetCard.mp hS).2]),
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (pow_nonneg hp_mem.1 _) (pow_nonneg (sub_nonneg.mpr hp_mem.2) _)))]
  ring
/-- Iterated coupled chain `F_{c,n}^t(x; W)` started at `x ∈ Ω_n` and driven by `W`. -/
noncomputable def coupledChain (c : ℝ) (n : ℕ) :
    ℕ → OmegaState n → (ℕ → Fin n → ℝ) → OmegaState n
  | 0, x, _ => x
  | t + 1, x, W => fcn c n (coupledChain c n t x W) (W t)
@[simp, grind =] lemma coupledChain_zero (c : ℝ) (n : ℕ) (x : OmegaState n)
    (W : ℕ → Fin n → ℝ) : coupledChain c n 0 x W = x := (rfl)
@[simp, grind =] lemma coupledChain_succ (c : ℝ) (n t : ℕ) (x : OmegaState n)
    (W : ℕ → Fin n → ℝ) :
    coupledChain c n (t + 1) x W = fcn c n (coupledChain c n t x W) (W t) := (rfl)
/-- One-step synchronous coupling kernel on `Ω_n × Ω_n` under `uniVecMeasure n`. -/
noncomputable def coupledStepKernel (c : ℝ) (n : ℕ) :
    Kernel (OmegaState n × OmegaState n) (OmegaState n × OmegaState n) :=
  Kernel.ofFunOfCountable fun p ↦ (uniVecMeasure n).map fun u ↦ (fcn c n p.1 u, fcn c n p.2 u)
lemma coupledStepKernel_apply (c : ℝ) (n : ℕ) (p : OmegaState n × OmegaState n) :
    coupledStepKernel c n p =
      (uniVecMeasure n).map fun u ↦ (fcn c n p.1 u, fcn c n p.2 u) := (rfl)
/-- `coupledStepKernel c n` is a Markov kernel on `Ω_n × Ω_n`. -/
instance instIsMarkovKernelCoupledStepKernel (c : ℝ) (n : ℕ) :
    IsMarkovKernel (coupledStepKernel c n) := ⟨fun p ↦ by
  rw [coupledStepKernel_apply]
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_fcn c n p.1).prodMk (measurable_fcn c n p.2)).aemeasurable).mpr inferInstance⟩
private lemma measurable_of_countable_fst {α β γ : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSpace γ] {F : α → β → γ}
    (hF : ∀ a, Measurable (F a)) : Measurable fun p : α × β ↦ F p.1 p.2 := fun s hs ↦ by
  rw [show (fun p : α × β ↦ F p.1 p.2) ⁻¹' s = ⋃ a : α, ({a} : Set α) ×ˢ (F a ⁻¹' s) by
    ext ⟨a, b⟩; simp]
  exact MeasurableSet.iUnion fun a ↦ (measurableSet_singleton a).prod (hF a hs)
private lemma measurable_coupledChain (c : ℝ) (n t : ℕ) (x : OmegaState n) :
    Measurable (coupledChain c n t x) :=
  Nat.rec measurable_const (fun m ih ↦
    (measurable_of_countable_fst (measurable_fcn c n)).comp (ih.prodMk (measurable_pi_apply m))) t
private lemma coupledChain_succ_eq_shift (c : ℝ) (n t : ℕ) (x : OmegaState n)
    (W : ℕ → Fin n → ℝ) : coupledChain c n (t + 1) x W =
      coupledChain c n t (fcn c n x (W 0)) (fun k ↦ W (k + 1)) := by
  induction t generalizing x W with
  | zero => rfl | succ t ih => rw [coupledChain_succ, ih x W, coupledChain_succ]
private lemma infinitePi_map_split_zero {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] :
    (Measure.infinitePi fun _ : ℕ ↦ ν).map (fun W : ℕ → E ↦ (W 0, fun k ↦ W (k + 1))) =
      ν.prod (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  classical
  let μW : Measure (ℕ → E) := Measure.infinitePi fun _ : ℕ ↦ ν
  let split0 (W : ℕ → E) : E × (ℕ → E) := (W 0, fun k ↦ W (k + 1))
  let unsplit0 (p : E × (ℕ → E)) (k : ℕ) : E := Nat.casesOn k p.1 p.2
  have hms : Measurable split0 :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
  have hmu : Measurable unsplit0 := measurable_pi_iff.mpr fun k ↦
    Nat.casesOn k measurable_fst fun m ↦ (measurable_pi_apply m).comp measurable_snd
  have hunsplit_eq : (ν.prod μW).map unsplit0 = μW := Measure.eq_infinitePi _ fun s t ht ↦ by
    rw [Measure.map_apply hmu (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
    let s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn
    let A : Set E := if 0 ∈ s then t 0 else Set.univ
    let B : Set (ℕ → E) := Set.pi (s' : Set ℕ) fun k ↦ t (k + 1)
    rw [show unsplit0 ⁻¹' Set.pi (s : Set ℕ) t = A ×ˢ B by
      ext ⟨u, W⟩; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, B, s',
        Finset.mem_preimage, unsplit0]
      refine ⟨fun h ↦ ⟨if h0 : 0 ∈ s then by simpa [A, h0] using h 0 h0 else by simp [A, h0],
          fun k hk ↦ h (k + 1) hk⟩, fun ⟨hu, hW⟩ i hi ↦ ?_⟩
      cases i with | zero => simpa [A, hi] using hu | succ k => exact hW k hi,
      Measure.prod_prod, show μW B = ∏ i ∈ s.erase 0, ν (t i) by
        rw [Measure.infinitePi_pi _ (fun k _ ↦ ht (k + 1))]
        refine Finset.prod_bij (fun k _ ↦ k + 1) (fun k hk ↦ Finset.mem_erase.mpr
          ⟨Nat.succ_ne_zero k, (Finset.mem_preimage (f := Nat.succ)).mp hk⟩)
          (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
        obtain ⟨hne, his⟩ := Finset.mem_erase.mp hi
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
        exact ⟨k, (Finset.mem_preimage (f := Nat.succ)).mpr his, rfl⟩]
    by_cases h0 : 0 ∈ s
    · simpa [A, h0] using Finset.mul_prod_erase s (fun i ↦ ν (t i)) h0
    · simp [A, h0]
  change μW.map split0 = ν.prod μW; nth_rw 1 [← hunsplit_eq]
  rw [Measure.map_map hms hmu, show split0 ∘ unsplit0 = id from funext fun ⟨_, _⟩ ↦ rfl,
    Measure.map_id]
/-- Joint law of `(coupledChain c n t x W, coupledChain c n t x' W)` under `infinitePi`. -/
theorem map_coupledChain_pair_infinitePi (c : ℝ) (n t : ℕ) (x x' : OmegaState n) :
    (Measure.infinitePi fun _ : ℕ ↦ uniVecMeasure n).map
        (fun W ↦ (coupledChain c n t x W, coupledChain c n t x' W)) =
      (coupledStepKernel c n ^ t) (x, x') := by
  let μW : Measure (ℕ → Fin n → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniVecMeasure n
  induction t generalizing x x' with
  | zero =>
    change μW.map (fun _ ↦ (x, x')) = Kernel.id (x, x'); ext s hs
    rw [Measure.map_apply measurable_const hs, Kernel.id_apply]
    by_cases hmem : (x, x') ∈ s <;> simp [hmem]
  | succ t ih =>
    let split0 (W : ℕ → Fin n → ℝ) : (Fin n → ℝ) × (ℕ → Fin n → ℝ) := (W 0, fun k ↦ W (k + 1))
    let G (q : (Fin n → ℝ) × (ℕ → Fin n → ℝ)) : OmegaState n × OmegaState n :=
      (coupledChain c n t (fcn c n x q.1) q.2, coupledChain c n t (fcn c n x' q.1) q.2)
    have hms : Measurable split0 :=
      (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
    have hmG : Measurable G := (measurable_of_countable_fst fun p : OmegaState n × OmegaState n ↦
      (measurable_coupledChain c n t p.1).prodMk (measurable_coupledChain c n t p.2)).comp
      (((measurable_fcn c n x).prodMk (measurable_fcn c n x')).comp measurable_fst |>.prodMk
        measurable_snd)
    change μW.map (fun W ↦ (coupledChain c n (t + 1) x W, coupledChain c n (t + 1) x' W)) = _
    rw [show (fun W ↦ (coupledChain c n (t + 1) x W, coupledChain c n (t + 1) x' W)) = G ∘ split0
        from funext fun W ↦ by dsimp only [G, split0, Function.comp_apply]; rw [
          coupledChain_succ_eq_shift, coupledChain_succ_eq_shift],
      ← Measure.map_map hmG hms,
      show μW.map split0 = (uniVecMeasure n).prod μW from infinitePi_map_split_zero _,
      show coupledStepKernel c n ^ (t + 1) =
        (coupledStepKernel c n ^ t) ∘ₖ coupledStepKernel c n by rw [Kernel.pow_add, pow_one]]
    ext s hs; rw [Measure.map_apply hmG hs, Measure.prod_apply (hmG hs),
      Kernel.comp_apply' _ _ _ hs, coupledStepKernel_apply,
      lintegral_map (Kernel.measurable_coe _ hs)
        ((measurable_fcn c n x).prodMk (measurable_fcn c n x'))]
    refine lintegral_congr fun u ↦ ?_
    have hi := congrArg (fun μ : Measure _ ↦ μ s) (ih (fcn c n x u) (fcn c n x' u))
    rwa [Measure.map_apply
      ((measurable_coupledChain c n t _).prodMk (measurable_coupledChain c n t _)) hs] at hi
/-- First marginal of `coupledStepKernel c n p` equals `gibbsKernel c n p.1` (`n > 0`). -/
theorem map_fst_coupledStepKernel {n : ℕ} (hn : 0 < n) (c : ℝ) (p : OmegaState n × OmegaState n) :
    (coupledStepKernel c n p).map Prod.fst = gibbsKernel c n p.1 := by
  rw [coupledStepKernel_apply,
    Measure.map_map measurable_fst ((measurable_fcn c n p.1).prodMk (measurable_fcn c n p.2))]
  exact map_fcn_uniVecMeasure hn c p.1
/-- Second marginal of `coupledStepKernel c n p` equals `gibbsKernel c n p.2` (`n > 0`). -/
theorem map_snd_coupledStepKernel {n : ℕ} (hn : 0 < n) (c : ℝ) (p : OmegaState n × OmegaState n) :
    (coupledStepKernel c n p).map Prod.snd = gibbsKernel c n p.2 := by
  rw [coupledStepKernel_apply,
    Measure.map_map measurable_snd ((measurable_fcn c n p.1).prodMk (measurable_fcn c n p.2))]
  exact map_fcn_uniVecMeasure hn c p.2
private lemma map_coupledStepKernel_pow_proj {n : ℕ} (c : ℝ)
    {proj : OmegaState n × OmegaState n → OmegaState n} (hproj : Measurable proj)
    (h1 : ∀ p, (coupledStepKernel c n p).map proj = gibbsKernel c n (proj p))
    (t : ℕ) (p : OmegaState n × OmegaState n) :
    ((coupledStepKernel c n ^ t) p).map proj = (gibbsKernel c n ^ t) (proj p) := by
  induction t generalizing p with
  | zero =>
    ext s hs; rw [Measure.map_apply hproj hs]
    change Kernel.id p (proj ⁻¹' s) = Kernel.id (proj p) s
    rw [Kernel.id_apply, Kernel.id_apply]; by_cases h : proj p ∈ s <;> simp [h]
  | succ t ih =>
    rw [show coupledStepKernel c n ^ (t + 1) =
          (coupledStepKernel c n ^ t) ∘ₖ coupledStepKernel c n by rw [Kernel.pow_add, pow_one],
      show gibbsKernel c n ^ (t + 1) = (gibbsKernel c n ^ t) ∘ₖ gibbsKernel c n by
        rw [Kernel.pow_add, pow_one]]
    ext s hs; rw [Measure.map_apply hproj hs, Kernel.comp_apply' _ _ _ (hproj hs),
      Kernel.comp_apply' _ _ _ hs, ← h1 p, lintegral_map (Kernel.measurable_coe _ hs) hproj]
    exact lintegral_congr fun q ↦ by
      simpa [Measure.map_apply hproj hs] using congrArg (fun μ : Measure _ ↦ μ s) (ih q)
/-- Marginal law of `coupledChain c n t x` under `infinitePi` equals `(gibbsKernel c n ^ t) x`. -/
theorem map_coupledChain_infinitePi {n : ℕ} (hn : 0 < n) (c : ℝ) (t : ℕ) (x : OmegaState n) :
    (Measure.infinitePi fun _ : ℕ ↦ uniVecMeasure n).map (coupledChain c n t x) =
      (gibbsKernel c n ^ t) x := by
  rw [show coupledChain c n t x = Prod.fst ∘ fun W ↦
      (coupledChain c n t x W, coupledChain c n t x W) from rfl, ← Measure.map_map measurable_fst
    ((measurable_coupledChain c n t x).prodMk (measurable_coupledChain c n t x)),
    map_coupledChain_pair_infinitePi,
    map_coupledStepKernel_pow_proj c measurable_fst (map_fst_coupledStepKernel hn c) t (x, x)]
/-! ### 2. Expected coupling distance and local contraction -/
private lemma integrable_fcn_coe (c : ℝ) (n : ℕ) (x : OmegaState n) :
    Integrable (fun u : Fin n → ℝ ↦ (fcn c n x u : ℝ)) (uniVecMeasure n) :=
  Integrable.of_bound ((measurable_subtype_coe.comp (measurable_fcn c n x)).aestronglyMeasurable)
    1 (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (coe_nonneg _)]; exact coe_le_one _)
private lemma integral_fcn_coe {n : ℕ} (hn : 0 < n) (c : ℝ) (x : OmegaState n) :
    (∫ u, (fcn c n x u : ℝ) ∂uniVecMeasure n) = dynMap c x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set q := unitInterval.sigmoid (c * (x : ℝ))
  have hlaw := ProbabilityTheory.integral_of_hasLaw_binomial (n := n) (p := q) (X := id)
    ⟨aemeasurable_id, Measure.map_id⟩
  rw [ProbabilityTheory.integral_map_cast_binomial] at hlaw; dsimp only [id_eq] at hlaw
  rw [← integral_map (measurable_fcn c n x).aemeasurable
      (measurable_of_finite (fun z : OmegaState n ↦ (z : ℝ))).aestronglyMeasurable,
    map_fcn_uniVecMeasure hn c x, gibbsKernel_apply, integral_map
      (measurable_of_countable _).aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    ProbabilityTheory.integral_binomial, show (∑ k ∈ Finset.Iic n, ((n.choose k : ℝ) *
      (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (n - k)) • (ofNatGrid n k : ℝ)) = (∑ k ∈ Finset.Iic n,
      ((n.choose k : ℝ) * (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (n - k)) • (k : ℝ)) / (n : ℝ) by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ofNatGrid_of_le (Finset.mem_Iic.mp hk), coe_ofFinGrid, smul_eq_mul, smul_eq_mul]
      ring, hlaw, dynMap_apply]
  change (Real.sigmoid (c * (x : ℝ)) * (n : ℝ)) / (n : ℝ) = _; field_simp [hn0]
/-- Exact `L¹` synchronous coupling identity
`E_{U ~ Uni(0,1)^n} |f_{c,n}(x; U) - f_{c,n}(x'; U)| = |m_c(x) - m_c(x')|` (`n > 0`). -/
theorem integral_abs_fcn_sub {n : ℕ} (hn : 0 < n) (c : ℝ) (x x' : OmegaState n) :
    (∫ u, |(fcn c n x u : ℝ) - (fcn c n x' u : ℝ)| ∂uniVecMeasure n) =
      |dynMap c x - dynMap c x'| := by
  have hord {a b : OmegaState n} (hab : dynMap c a ≤ dynMap c b) :
      (∫ u, |(fcn c n b u : ℝ) - (fcn c n a u : ℝ)| ∂uniVecMeasure n) =
        dynMap c b - dynMap c a := by
    have hle (u : Fin n → ℝ) : (fcn c n a u : ℝ) ≤ (fcn c n b u : ℝ) := by
      simp only [coe_fcn]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
        Set.indicator_le_indicator_of_subset (Set.Icc_subset_Icc_right hab)
          (fun _ ↦ zero_le_one) (u i)) (by positivity)
    rw [show (fun u : Fin n → ℝ ↦ |(fcn c n b u : ℝ) - (fcn c n a u : ℝ)|) =
        fun u ↦ (fcn c n b u : ℝ) - (fcn c n a u : ℝ) from
          funext fun u ↦ abs_of_nonneg (sub_nonneg.mpr (hle u)),
      integral_sub (integrable_fcn_coe c n b) (integrable_fcn_coe c n a),
      integral_fcn_coe hn c b, integral_fcn_coe hn c a]
  rcases le_total (dynMap c x) (dynMap c x') with hle | hle
  · simp_rw [abs_sub_comm (fcn c n x _ : ℝ) (fcn c n x' _ : ℝ)]
    rw [hord hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  · rw [hord hle, abs_of_nonneg (sub_nonneg.mpr hle)]
/-- Local synchronous coupling contraction when `c > cStar` (`Lemma 5`). -/
theorem exists_coupling_contraction {c : ℝ} (hc : cStar < c) :
    ∃ ε_c > 0, ∃ γ_c ∈ Set.Ico (0 : ℝ) 1, ∀ n : ℕ, 0 < n → ∀ x x' : OmegaState n,
      (∫ u, |(fcn c n x u : ℝ) - (fcn c n x' u : ℝ)| ∂uniVecMeasure n) ≤
        if (x : ℝ) ∈ Set.Icc (fixedPoint c - ε_c) (fixedPoint c + ε_c) ∧
            (x' : ℝ) ∈ Set.Icc (fixedPoint c - ε_c) (fixedPoint c + ε_c) then
          min (|c| / 4) γ_c * |(x : ℝ) - (x' : ℝ)|
        else (|c| / 4) * |(x : ℝ) - (x' : ℝ)| := by
  let x₀ := fixedPoint c
  have hd_lt : |deriv (dynMap c) x₀| < 1 := abs_deriv_dynMap_fixedPoint_lt_one hc
  let γ_c : ℝ := (|deriv (dynMap c) x₀| + 1) / 2
  have hγ_mem : γ_c ∈ Set.Ico (0 : ℝ) 1 := ⟨by positivity, by dsimp [γ_c]; linarith⟩
  have hcont : Continuous (fun z : ℝ ↦ |deriv (dynMap c) z|) := by
    rw [show (fun z ↦ |deriv (dynMap c) z|) = fun z ↦ |c * dynMap c z * (1 - dynMap c z)| from
      funext fun z ↦ by rw [deriv_dynMap]]; fun_prop
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := x₀))
    ((1 - |deriv (dynMap c) x₀|) / 2) (by linarith)
  let ε_c : ℝ := δ / 2
  have hderiv_le (z : ℝ) (hz : z ∈ Set.Icc (x₀ - ε_c) (x₀ + ε_c)) : |deriv (dynMap c) z| ≤ γ_c :=
    by have hlt := hδ (show dist z x₀ < δ by rw [Real.dist_eq, abs_lt]; exact
        ⟨by dsimp [ε_c] at hz; linarith [hz.1], by dsimp [ε_c] at hz; linarith [hz.2]⟩)
       rw [Real.dist_eq, abs_lt] at hlt; dsimp [γ_c]; linarith
  refine ⟨ε_c, half_pos hδ_pos, γ_c, hγ_mem, fun n hn x x' ↦ ?_⟩
  rw [integral_abs_fcn_sub hn c x x']; split_ifs with hnear
  · rw [min_mul_of_nonneg _ _ (abs_nonneg _)]; refine le_min (abs_dynMap_sub_le c x x') ?_
    simpa [Real.norm_eq_abs] using
      (convex_Icc (x₀ - ε_c) (x₀ + ε_c)).norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ (hasDerivAt_dynMap c z).differentiableAt)
        (fun z hz ↦ by simpa [Real.norm_eq_abs] using hderiv_le z hz) hnear.2 hnear.1
  · exact abs_dynMap_sub_le c x x'
/-! ### 3. Lyapunov function `V_c` and drift condition -/
/-- Drift Lyapunov function `V_c(x) = |m_c(x) - x_c^*| + |x - x_c^*|`. -/
noncomputable def driftLyapunov (c x : ℝ) : ℝ := |dynMap c x - fixedPoint c| + |x - fixedPoint c|
lemma driftLyapunov_def (c x : ℝ) :
    driftLyapunov c x = |dynMap c x - fixedPoint c| + |x - fixedPoint c| := (rfl)
lemma driftLyapunov_nonneg (c x : ℝ) : 0 ≤ driftLyapunov c x :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)
lemma driftLyapunov_le_two (c : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    driftLyapunov c x ≤ 2 := by
  obtain ⟨hm0, hm1⟩ := dynMap_mem_Ioo c x; obtain ⟨hf0, hf1⟩ := fixedPoint_mem_Ioo c
  have h1 : |dynMap c x - fixedPoint c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |x - fixedPoint c| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [driftLyapunov_def]; linarith
/-- Uniform drift condition for `gibbsKernel c n` when `c > cStar` (`Lemma 6`). -/
theorem exists_drift_condition {c : ℝ} (hc : cStar < c) :
    ∃ lam_c ∈ Set.Ico (0 : ℝ) 1, ∃ L_cn : ℕ → ℝ, Tendsto L_cn atTop (𝓝 0) ∧
      ∀ n : ℕ, 0 < n → ∀ x : OmegaState n,
        (∑ x' : OmegaState n, (gibbsKernel c n x).real {x'} * driftLyapunov c x') ≤
          lam_c * driftLyapunov c x + L_cn n := by
  obtain ⟨k_c, ⟨hk0, hk1⟩, hcontract⟩ := exists_contraction_dynMap_sq hc
  let D : ℝ := 1 + |c| / 4; have hD_pos : 0 < D := by dsimp [D]; linarith [abs_nonneg c]
  let lam_c : ℝ := 1 - (1 - k_c) / D
  have hlam_mem : lam_c ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hD_pos).mpr (by dsimp [D]; linarith [abs_nonneg c])),
      sub_lt_self 1 (div_pos (by linarith) hD_pos)⟩
  let L_cn : ℕ → ℝ := fun n ↦ D * Real.sqrt (Real.pi / (2 * (n : ℝ)))
  have hL_tendsto : Tendsto L_cn atTop (𝓝 0) := by
    have h0 := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop' (by norm_num : (0 : ℝ) < 2)) :
      Tendsto (fun n : ℕ ↦ Real.pi / (2 * (n : ℝ))) atTop (𝓝 0))
    rw [Real.sqrt_zero] at h0
    have hm := tendsto_const_nhds (x := D).mul h0; rwa [mul_zero] at hm
  refine ⟨lam_c, hlam_mem, L_cn, hL_tendsto, fun n hn x ↦ ?_⟩
  let x₀ := fixedPoint c
  have hsum_prob : (∑ x' : OmegaState n, (gibbsKernel c n x).real {x'}) = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hpt (x' : OmegaState n) : driftLyapunov c x' ≤
      |(dynMap c)^[2] x - x₀| + |dynMap c x - x₀| + D * |(x' : ℝ) - dynMap c x| := by
    have htri := abs_sub_le (dynMap c x') (dynMap c (dynMap c x)) x₀
    have hlip := abs_dynMap_sub_le c x' (dynMap c x)
    have hit : (dynMap c)^[2] x = dynMap c (dynMap c x) := by
      rw [Function.iterate_succ_apply', Function.iterate_one]
    rw [← hit] at htri hlip; have h2 := abs_sub_le (x' : ℝ) (dynMap c x) x₀
    change |dynMap c x' - x₀| + |(x' : ℝ) - x₀| ≤
      |(dynMap c)^[2] x - x₀| + |dynMap c x - x₀| + (1 + |c| / 4) * |(x' : ℝ) - dynMap c x|
    linarith
  have hstep1 : (∑ x' : OmegaState n, (gibbsKernel c n x).real {x'} * driftLyapunov c x') ≤
      |(dynMap c)^[2] x - x₀| + |dynMap c x - x₀| + L_cn n := by
    refine (Finset.sum_le_sum fun x' _ ↦
      mul_le_mul_of_nonneg_left (hpt x') measureReal_nonneg).trans ?_
    rw [show (∑ x' : OmegaState n, (gibbsKernel c n x).real {x'} *
        (|(dynMap c)^[2] x - x₀| + |dynMap c x - x₀| + D * |(x' : ℝ) - dynMap c x|)) =
      (∑ x', (gibbsKernel c n x).real {x'}) * (|(dynMap c)^[2] x - x₀| + |dynMap c x - x₀|) +
        D * ∑ x', (gibbsKernel c n x).real {x'} * |(x' : ℝ) - dynMap c x| by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum_prob, one_mul]
    linarith [mul_le_mul_of_nonneg_left (sum_gibbsKernel_mul_abs_sub_dynMap_le hn c x) hD_pos.le]
  have hsq : |(dynMap c)^[2] x - x₀| ≤ k_c * |(x : ℝ) - x₀| := by
    simpa [x₀, iterate_dynMap_fixedPoint c 2] using
      hcontract x (coe_mem_Icc x) x₀ (fixedPoint_mem_Icc c)
  have hlip0 : |dynMap c x - x₀| ≤ (|c| / 4) * |(x : ℝ) - x₀| := by
    simpa [x₀, dynMap_fixedPoint c] using abs_dynMap_sub_le c x x₀
  have hbound : driftLyapunov c x ≤ D * |(x : ℝ) - x₀| := by
    change |dynMap c x - x₀| + |(x : ℝ) - x₀| ≤ (1 + |c| / 4) * |(x : ℝ) - x₀|; linarith
  have hdiv : ((1 - k_c) / D) * driftLyapunov c x ≤ (1 - k_c) * |(x : ℝ) - x₀| :=
    (div_mul_eq_mul_div _ _ _).trans_le ((div_le_iff₀ hD_pos).mpr
      (by linarith [mul_le_mul_of_nonneg_left hbound (by linarith : 0 ≤ 1 - k_c)]))
  have hexpand : lam_c * driftLyapunov c x =
      driftLyapunov c x - ((1 - k_c) / D) * driftLyapunov c x := by dsimp [lam_c]; ring
  have hdef := driftLyapunov_def c x; dsimp [x₀] at *; linarith
/-! ### 4. Weighted coupling contraction, geometric convergence, and `O(log n)` mixing -/
private lemma sum_mul_rpow_le {α : Type*} [Fintype α] {p a b : α → ℝ} {r : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hr0 : 0 < r) (hr1 : r < 1) :
    (∑ i : α, p i * (a i ^ r * b i ^ (1 - r))) ≤
      (∑ i : α, p i * a i) ^ r * (∑ i : α, p i * b i) ^ (1 - r) := by
  have hr1_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
    ⟨by rw [inv_inv, inv_inv, add_sub_cancel, inv_one], inv_pos.mpr hr0, inv_pos.mpr hr1_pos⟩
    (f := fun i ↦ (p i * a i) ^ r) (g := fun i ↦ (p i * b i) ^ (1 - r))
    (fun i _ ↦ Real.rpow_nonneg (mul_nonneg (hp i) (ha i)) _)
    (fun i _ ↦ Real.rpow_nonneg (mul_nonneg (hp i) (hb i)) _)
  simp only [one_div, inv_inv] at h
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).le.trans (h.trans_eq ?_)
  · rw [Real.mul_rpow (hp i) (ha i), Real.mul_rpow (hp i) (hb i), mul_mul_mul_comm,
      ← Real.rpow_add_of_nonneg (hp i) hr0.le hr1_pos.le, add_sub_cancel, Real.rpow_one]
  · congr 2 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · rw [← Real.rpow_mul (mul_nonneg (hp i) (ha i)), mul_inv_cancel₀ hr0.ne', Real.rpow_one]
    · rw [← Real.rpow_mul (mul_nonneg (hp i) (hb i)), mul_inv_cancel₀ hr1_pos.ne', Real.rpow_one]
private lemma kernel_pow_sum_le {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (K : Kernel S S) [IsMarkovKernel K] {g : S → ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hstep : ∀ z : S, (∑ w : S, (K z).real {w} * g w) ≤ ρ * g z) (t : ℕ) (z : S) :
    (∑ w : S, ((K ^ t) z).real {w} * g w) ≤ ρ ^ t * g z := by
  induction t generalizing z with
  | zero =>
    rw [show (∑ w : S, ((K ^ 0) z).real {w} * g w) = g z by
      change (∑ w : S, (Measure.dirac z).real {w} * g w) = g z
      rw [Finset.sum_eq_single z (fun w _ hwz ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ z)))]
      · simp [Measure.real]
      · simp [Measure.real, Measure.dirac_apply' z (measurableSet_singleton w),
          (show z ∉ ({w} : Set S) from hwz.symm)], pow_zero, one_mul]
  | succ t ih =>
    have hck (w : S) :
        ((K ^ (t + 1)) z).real {w} = ∑ u : S, (K z).real {u} * ((K ^ t) u).real {w} := by
      rw [show K ^ (t + 1) = (K ^ t) ∘ₖ K by rw [Kernel.pow_add, pow_one],
        Measure.real, Kernel.comp_apply' _ _ _ (measurableSet_singleton w), lintegral_fintype,
        ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [ENNReal.toReal_mul, mul_comm]; rfl
    calc
      (∑ w : S, ((K ^ (t + 1)) z).real {w} * g w)
        = ∑ u : S, (K z).real {u} * (∑ w : S, ((K ^ t) u).real {w} * g w) := by
          simp_rw [hck, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ u : S, (K z).real {u} * (ρ ^ t * g u) :=
          Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (ih u) measureReal_nonneg
      _ = ρ ^ t * ∑ u : S, (K z).real {u} * g u := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ρ ^ (t + 1) * g z := (mul_le_mul_of_nonneg_left (hstep z) (pow_nonneg hρ t)).trans_eq
          (by rw [pow_succ]; ring)
private lemma probTvDist_le_coupling_ne {S : Type*} [MeasurableSpace S] {μ ν : Measure S}
    [IsFiniteMeasure μ] (γ : Measure (S × S)) (h1 : γ.map Prod.fst = μ)
    (h2 : γ.map Prod.snd = ν) : probTvDist μ ν ≤ γ.real {p : S × S | p.1 ≠ p.2} := by
  have htv := ProbabilityTheory.tvDist_le_two_mul_measureReal_compl_diagonal
    (TauCeti.IsCoupling.mk (by simpa [Measure.fst] using h1) (by simpa [Measure.snd] using h2))
  have hset : (Set.diagonal S)ᶜ = {p : S × S | p.1 ≠ p.2} := rfl
  rw [probTvDist_def]; rw [hset] at htv; linarith
private lemma probTvDist_pow_stationary_le {S : Type*} [MeasurableSpace S]
    (K : Kernel S S) [IsMarkovKernel K] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : K.Invariant π) (t : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hpair : ∀ x x' : S, probTvDist ((K ^ t) x) ((K ^ t) x') ≤ C) (x : S) :
    probTvDist ((K ^ t) x) π ≤ C := by
  have hdob : dobrushinCoeff (K ^ t) ≤ C := (dobrushinCoeff_le_iff hC).mpr fun y y' ↦ by
    have h := hpair y y'; rw [probTvDist_def] at h; linarith
  have htv := tvDist_comp_le_mul_dobrushinCoeff (K ^ t) (μ := Measure.dirac x) (μ' := π) (by simp)
  rw [show (K ^ t) ∘ₘ Measure.dirac x = (K ^ t) x from Measure.ext fun s hs ↦ by
    rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
      lintegral_dirac' _ (Kernel.measurable_coe _ hs)], (hπ.pow t).def] at htv
  have hd : tvDist (Measure.dirac x) π ≤ 2 := tvDist_le_add.trans_eq (by simp; norm_num)
  rw [probTvDist_def]; linarith [htv.trans (mul_le_mul hdob hd tvDist_nonneg hC)]
private lemma sum_coupledStepKernel_proj {n : ℕ} (c : ℝ) (p : OmegaState n × OmegaState n)
    {proj : OmegaState n × OmegaState n → OmegaState n} (hproj : Measurable proj)
    {μ : Measure (OmegaState n)} [IsFiniteMeasure μ]
    (hmap : (coupledStepKernel c n p).map proj = μ) (g : OmegaState n → ℝ) :
    (∑ q, (coupledStepKernel c n p).real {q} * g (proj q)) = ∑ z, μ.real {z} * g z := by
  rw [← show (∫ q, g (proj q) ∂coupledStepKernel c n p) =
        ∑ q, (coupledStepKernel c n p).real {q} * g (proj q) by
      rw [integral_fintype Integrable.of_finite]; rfl,
    ← show (∫ z, g z ∂μ) = ∑ z, μ.real {z} * g z by
      rw [integral_fintype Integrable.of_finite]; rfl, ← hmap,
    integral_map hproj.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
private lemma rpow_prod_le {S₁ S₂ c₁ c₂ d w r : ℝ} (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hd : 0 ≤ d) (hw : 0 ≤ w) (hr0 : 0 ≤ r) (hr1 : 0 ≤ 1 - r)
    (hle₁ : S₁ ≤ c₁ * d) (hle₂ : S₂ ≤ c₂ * w) :
    S₁ ^ r * S₂ ^ (1 - r) ≤ (c₁ ^ r * c₂ ^ (1 - r)) * (d ^ r * w ^ (1 - r)) :=
  (mul_le_mul (Real.rpow_le_rpow hS₁ hle₁ hr0) (Real.rpow_le_rpow hS₂ hle₂ hr1)
    (Real.rpow_nonneg hS₂ _) (Real.rpow_nonneg (mul_nonneg hc₁ hd) _)).trans_eq <| by
      rw [Real.mul_rpow hc₁ hd, Real.mul_rpow hc₂ hw, mul_mul_mul_comm]
private lemma exists_weighted_contraction_params (c : ℝ) {ε_c γ₀ lam_c : ℝ}
    (hε_pos : 0 < ε_c) (hγ₀_lt1 : γ₀ < 1) (hlam_nn : 0 ≤ lam_c) (hlam_lt1 : lam_c < 1) :
    ∃ δ > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ_c ∈ Set.Ioo (0 : ℝ) 1,
      (max γ₀ (1 / 2)) ^ r * (2 * δ + 1) ^ (1 - r) = ρ_c ∧
      (max (|c| / 4) 1) ^ r * ((ε_c * lam_c + 2) / (ε_c + 2)) ^ (1 - r) = ρ_c ∧
      ∀ Ln ≤ δ, lam_c + (2 * Ln + 1 - lam_c) / (ε_c + 1) ≤ (ε_c * lam_c + 2) / (ε_c + 2) := by
  let γ : ℝ := max γ₀ (1 / 2); let M : ℝ := max (|c| / 4) 1
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by norm_num) (le_max_right γ₀ (1 / 2))
  have hlogγ_neg : Real.log γ < 0 := Real.log_neg hγ_pos (max_lt hγ₀_lt1 (by norm_num))
  have hM_ge1 : 1 ≤ M := le_max_right _ _; have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  let β : ℝ := (ε_c * lam_c + 2) / (ε_c + 2); have hβ_pos : 0 < β := by positivity
  have hlogβ_neg : Real.log β < 0 :=
    Real.log_neg hβ_pos ((div_lt_one (by positivity)).mpr (by nlinarith))
  let δ : ℝ := min ((1 - lam_c) * ε_c / (2 * (ε_c + 2)))
    ((Real.log γ * Real.log β) / (4 * (Real.log M + 1)))
  have hδ_pos : 0 < δ := lt_min (div_pos (mul_pos (sub_pos.mpr hlam_lt1) hε_pos) (by positivity))
    (div_pos (mul_pos_of_neg_of_neg hlogγ_neg hlogβ_neg) (by linarith [Real.log_nonneg hM_ge1]))
  let A : ℝ := 2 * δ + 1; have hA_pos : 0 < A := by dsimp [A]; positivity
  have hlogA_pos : 0 < Real.log A := Real.log_pos (by dsimp [A]; linarith)
  have hlogAM_lt : Real.log A * Real.log M < Real.log γ * Real.log β := by
    have hlogA_le : Real.log A ≤ 2 * δ := by
      have h := Real.log_le_sub_one_of_pos hA_pos; dsimp [A] at h ⊢; linarith
    have hm := (le_div_iff₀ (by linarith [Real.log_nonneg hM_ge1] :
      0 < 4 * (Real.log M + 1))).mp (min_le_right _ _ : δ ≤ _)
    nlinarith [mul_le_mul_of_nonneg_right hlogA_le (Real.log_nonneg hM_ge1)]
  let N_exp : ℝ := Real.log A - Real.log β; have hN_pos : 0 < N_exp := by dsimp [N_exp]; linarith
  let D_exp : ℝ := -Real.log γ + Real.log M + N_exp
  have hD_gt_N : N_exp < D_exp := by dsimp [D_exp]; linarith [Real.log_nonneg hM_ge1]
  have hD_pos : 0 < D_exp := hN_pos.trans hD_gt_N; let r : ℝ := N_exp / D_exp
  have hr_pos : 0 < r := div_pos hN_pos hD_pos
  have hr_lt1 : r < 1 := (div_lt_one hD_pos).mpr hD_gt_N
  have h1sub_r : 1 - r = (-Real.log γ + Real.log M) / D_exp := by
    dsimp only [r]; rw [one_sub_div hD_pos.ne']; dsimp only [D_exp]; ring
  let ρ_c : ℝ := Real.exp ((-Real.log γ * Real.log β + Real.log A * Real.log M) / D_exp)
  have hρ_mem : ρ_c ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hD_pos)⟩
  have hρ_eq1 : γ ^ r * A ^ (1 - r) = ρ_c := by
    rw [Real.rpow_def_of_pos hγ_pos, Real.rpow_def_of_pos hA_pos, ← Real.exp_add]
    dsimp only [ρ_c]; congr 1; rw [h1sub_r]; simp only [r, N_exp, div_eq_mul_inv]; ring
  have hρ_eq2 : M ^ r * β ^ (1 - r) = ρ_c := by
    rw [Real.rpow_def_of_pos hM_pos, Real.rpow_def_of_pos hβ_pos, ← Real.exp_add]
    dsimp only [ρ_c]; congr 1; rw [h1sub_r]; simp only [r, N_exp, div_eq_mul_inv]; ring
  refine ⟨δ, hδ_pos, r, ⟨hr_pos, hr_lt1⟩, ρ_c, hρ_mem, hρ_eq1, hρ_eq2, fun Ln hLn_le ↦ ?_⟩
  have hpos1 : 0 < ε_c + 1 := by positivity
  have hpos2 : 0 < ε_c + 2 := by positivity
  have hδ1 : δ * (2 * (ε_c + 2)) ≤ (1 - lam_c) * ε_c :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hLn_mul := mul_le_mul_of_nonneg_right hLn_le (by positivity : 0 ≤ 2 * (ε_c + 2))
  refine sub_nonneg.mp ?_
  rw [show β - (lam_c + (2 * Ln + 1 - lam_c) / (ε_c + 1)) =
      ((1 - lam_c) * ε_c - 2 * Ln * (ε_c + 2)) / ((ε_c + 1) * (ε_c + 2)) by
      dsimp only [β]; field_simp [hpos1.ne', hpos2.ne']; ring]
  exact div_nonneg (by linarith) (by positivity)
/-- Geometric total-variation convergence of `gibbsKernel c n` when `c > cStar` (`Proposition
7`). -/
theorem exists_geometric_convergence {c : ℝ} (hc : cStar < c) :
    ∃ ρ_c ∈ Set.Ioo (0 : ℝ) 1, ∃ n_c : ℕ, 0 < n_c ∧
      ∀ n ≥ n_c, ∀ (t : ℕ) (x : OmegaState n),
        probTvDist ((gibbsKernel c n ^ t) x) (gibbsStationary c n) ≤ 5 * (n : ℝ) * ρ_c ^ t := by
  obtain ⟨ε_c, hε_pos, γ₀, ⟨_, hγ₀_lt1⟩, hcontr⟩ := exists_coupling_contraction hc
  obtain ⟨lam_c, ⟨hlam_nn, hlam_lt1⟩, L_cn, hL_tendsto, hdrift⟩ := exists_drift_condition hc
  obtain ⟨δ, hδ_pos, r, ⟨hr_pos, hr_lt1⟩, ρ_c, ⟨hρ_pos, hρ_lt1⟩, hρ_eq1, hρ_eq2, hcoef⟩ :=
    exists_weighted_contraction_params c hε_pos hγ₀_lt1 hlam_nn hlam_lt1
  let γ : ℝ := max γ₀ (1 / 2); let M : ℝ := max (|c| / 4) 1
  let β : ℝ := (ε_c * lam_c + 2) / (ε_c + 2); let A : ℝ := 2 * δ + 1
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by norm_num) (le_max_right γ₀ (1 / 2))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hβ_pos : 0 < β := by positivity
  have hA_pos : 0 < A := by dsimp [A]; positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hL_tendsto.eventually (gt_mem_nhds hδ_pos))
  refine ⟨ρ_c, ⟨hρ_pos, hρ_lt1⟩, max N₀ 1, lt_of_lt_of_le Nat.one_pos (le_max_right N₀ 1),
    fun n hn t ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos ((le_max_right N₀ 1).trans hn)
  let Ln : ℝ := max (L_cn n) 0; have hLn_nn : 0 ≤ Ln := le_max_right _ _
  have hLn_le : Ln ≤ δ := max_le (hN₀ n ((le_max_left N₀ 1).trans hn)).le hδ_pos.le
  let Wf (p : OmegaState n × OmegaState n) : ℝ := driftLyapunov c p.1 + driftLyapunov c p.2 + 1
  have hWf_ge1 (p : OmegaState n × OmegaState n) : 1 ≤ Wf p := by
    dsimp only [Wf]; linarith [driftLyapunov_nonneg c p.1, driftLyapunov_nonneg c p.2]
  have hWf_le5 (p : OmegaState n × OmegaState n) : Wf p ≤ 5 := by
    dsimp only [Wf]
    linarith [driftLyapunov_le_two c (coe_mem_Icc p.1), driftLyapunov_le_two c (coe_mem_Icc p.2)]
  let Dr (p : OmegaState n × OmegaState n) : ℝ := |(p.1 : ℝ) - (p.2 : ℝ)| ^ r * Wf p ^ (1 - r)
  have hone_step (p : OmegaState n × OmegaState n) :
      (∑ q, (coupledStepKernel c n p).real {q} * Dr q) ≤ ρ_c * Dr p := by
    have hexp_dist : (∑ q, (coupledStepKernel c n p).real {q} * |(q.1 : ℝ) - (q.2 : ℝ)|) =
        ∫ u, |(fcn c n p.1 u : ℝ) - (fcn c n p.2 u : ℝ)| ∂uniVecMeasure n := by
      have h1 : (∫ q, |(q.1 : ℝ) - (q.2 : ℝ)| ∂coupledStepKernel c n p) =
          ∑ q, (coupledStepKernel c n p).real {q} * |(q.1 : ℝ) - (q.2 : ℝ)| := by
        rw [integral_fintype Integrable.of_finite]; rfl
      rw [← h1, coupledStepKernel_apply,
        integral_map ((measurable_fcn c n p.1).prodMk (measurable_fcn c n p.2)).aemeasurable
          (measurable_of_finite _).aestronglyMeasurable]
    have hexp_W : (∑ q, (coupledStepKernel c n p).real {q} * Wf q) ≤
        lam_c * Wf p + (2 * Ln + 1 - lam_c) := by
      have hprob1 : (∑ q : OmegaState n × OmegaState n, (coupledStepKernel c n p).real {q}) = 1 :=
        by rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
      rw [show (∑ q, (coupledStepKernel c n p).real {q} * Wf q) =
          (∑ q, (coupledStepKernel c n p).real {q} * driftLyapunov c q.1) +
            (∑ q, (coupledStepKernel c n p).real {q} * driftLyapunov c q.2) + 1 by
          dsimp only [Wf]; simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hprob1],
        sum_coupledStepKernel_proj c p measurable_fst
          (map_fst_coupledStepKernel hn_pos c p) (fun z : OmegaState n ↦ driftLyapunov c z),
        sum_coupledStepKernel_proj c p measurable_snd
          (map_snd_coupledStepKernel hn_pos c p) (fun z : OmegaState n ↦ driftLyapunov c z)]
      have hd1 := hdrift n hn_pos p.1; have hd2 := hdrift n hn_pos p.2
      have hL0 : L_cn n ≤ Ln := le_max_left _ _; dsimp only [Wf]; linarith
    refine (sum_mul_rpow_le (p := fun q ↦ (coupledStepKernel c n p).real {q})
      (a := fun q ↦ |(q.1 : ℝ) - (q.2 : ℝ)|) (b := Wf) (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ abs_nonneg _) (fun q ↦ zero_le_one.trans (hWf_ge1 q)) hr_pos hr_lt1).trans ?_
    have hS1_nn : 0 ≤ ∑ q, (coupledStepKernel c n p).real {q} * |(q.1 : ℝ) - (q.2 : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (abs_nonneg _)
    have hS2_nn : 0 ≤ ∑ q, (coupledStepKernel c n p).real {q} * Wf q :=
      Finset.sum_nonneg fun q _ ↦ mul_nonneg measureReal_nonneg (zero_le_one.trans (hWf_ge1 q))
    by_cases hV : driftLyapunov c p.1 + driftLyapunov c p.2 ≤ ε_c
    · have hmem : (p.1 : ℝ) ∈ Set.Icc (fixedPoint c - ε_c) (fixedPoint c + ε_c) ∧
          (p.2 : ℝ) ∈ Set.Icc (fixedPoint c - ε_c) (fixedPoint c + ε_c) := by
        have h1 : |(p.1 : ℝ) - fixedPoint c| ≤ ε_c := by
          have := driftLyapunov_nonneg c p.2; have := driftLyapunov_def c p.1
          linarith [abs_nonneg (dynMap c p.1 - fixedPoint c)]
        have h2 : |(p.2 : ℝ) - fixedPoint c| ≤ ε_c := by
          have := driftLyapunov_nonneg c p.1; have := driftLyapunov_def c p.2
          linarith [abs_nonneg (dynMap c p.2 - fixedPoint c)]
        rw [abs_le] at h1 h2; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hdist_le : (∑ q, (coupledStepKernel c n p).real {q} * |(q.1 : ℝ) - (q.2 : ℝ)|) ≤
          γ * |(p.1 : ℝ) - (p.2 : ℝ)| := by
        rw [hexp_dist]; refine (hcontr n hn_pos p.1 p.2).trans ?_; split_ifs
        exact mul_le_mul_of_nonneg_right
          ((min_le_right _ _).trans (le_max_left γ₀ (1 / 2))) (abs_nonneg _)
      have hW_le : (∑ q, (coupledStepKernel c n p).real {q} * Wf q) ≤ A * Wf p :=
        hexp_W.trans <| (by nlinarith [hWf_ge1 p] :
          lam_c * Wf p + (2 * Ln + 1 - lam_c) ≤ (2 * Ln + 1) * Wf p).trans
          (mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith)
            (zero_le_one.trans (hWf_ge1 p)))
      exact (rpow_prod_le hS1_nn hS2_nn hγ_pos.le hA_pos.le (abs_nonneg _)
        (zero_le_one.trans (hWf_ge1 p)) hr_pos.le (sub_pos.mpr hr_lt1).le hdist_le hW_le).trans_eq
        (by rw [show γ ^ r * A ^ (1 - r) = ρ_c from hρ_eq1])
    · push Not at hV
      have hdist_le : (∑ q, (coupledStepKernel c n p).real {q} * |(q.1 : ℝ) - (q.2 : ℝ)|) ≤
          M * |(p.1 : ℝ) - (p.2 : ℝ)| := by
        rw [hexp_dist, integral_abs_fcn_sub hn_pos c p.1 p.2]
        exact (abs_dynMap_sub_le c p.1 p.2).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      have hW_le : (∑ q, (coupledStepKernel c n p).real {q} * Wf q) ≤ β * Wf p := by
        have h1 : 2 * Ln + 1 - lam_c ≤ ((2 * Ln + 1 - lam_c) / (ε_c + 1)) * Wf p := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left (by dsimp only [Wf]; linarith) (by linarith)
        exact hexp_W.trans ((by linarith : lam_c * Wf p + (2 * Ln + 1 - lam_c) ≤
          (lam_c + (2 * Ln + 1 - lam_c) / (ε_c + 1)) * Wf p).trans
            (mul_le_mul_of_nonneg_right (hcoef Ln hLn_le) (zero_le_one.trans (hWf_ge1 p))))
      exact (rpow_prod_le hS1_nn hS2_nn hM_pos.le hβ_pos.le (abs_nonneg _)
        (zero_le_one.trans (hWf_ge1 p)) hr_pos.le (sub_pos.mpr hr_lt1).le hdist_le hW_le).trans_eq
        (by rw [show M ^ r * β ^ (1 - r) = ρ_c from hρ_eq2])
  refine probTvDist_pow_stationary_le (gibbsKernel c n) (gibbsKernel_invariant c n) t
    (by positivity) fun x₀ x' ↦ ?_
  let γ_t := (coupledStepKernel c n ^ t) (x₀, x')
  have htv_ne := probTvDist_le_coupling_ne γ_t
    (map_coupledStepKernel_pow_proj c measurable_fst (map_fst_coupledStepKernel hn_pos c) t _)
    (map_coupledStepKernel_pow_proj c measurable_snd (map_snd_coupledStepKernel hn_pos c) t _)
  have hmarkov : γ_t.real {q : OmegaState n × OmegaState n | q.1 ≠ q.2} ≤
      (n : ℝ) * ∑ q, γ_t.real {q} * |(q.1 : ℝ) - (q.2 : ℝ)| := by
    set NeSet : Set (OmegaState n × OmegaState n) := {q | q.1 ≠ q.2}
    rw [← NeSet.coe_toFinset, ← sum_measureReal_singleton, Finset.mul_sum,
      ← Finset.univ_inter NeSet.toFinset, ← Finset.sum_ite_mem]
    refine Finset.sum_le_sum fun q _ ↦ ?_; split_ifs with hq
    · have hsep := one_div_le_abs_sub_of_ne hn_pos (Set.mem_toFinset.mp hq)
      have h1 : 1 ≤ (n : ℝ) * |(q.1 : ℝ) - (q.2 : ℝ)| := (div_le_iff₀' (by positivity)).mp hsep
      linarith [mul_le_mul_of_nonneg_left h1 (measureReal_nonneg (μ := γ_t) (s := {q}))]
    · exact mul_nonneg (by positivity) (mul_nonneg measureReal_nonneg (abs_nonneg _))
  have hpt_le_Dr (q : OmegaState n × OmegaState n) : |(q.1 : ℝ) - (q.2 : ℝ)| ≤ Dr q := by
    obtain ⟨h10, h11⟩ := coe_mem_Icc q.1; obtain ⟨h20, h21⟩ := coe_mem_Icc q.2
    have hd_le1 : |(q.1 : ℝ) - (q.2 : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hd_rpow : |(q.1 : ℝ) - (q.2 : ℝ)| ≤ |(q.1 : ℝ) - (q.2 : ℝ)| ^ r := by
      rcases eq_or_lt_of_le (abs_nonneg ((q.1 : ℝ) - (q.2 : ℝ))) with h0 | hpos
      · rw [← h0, Real.zero_rpow hr_pos.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hd_le1 hr_lt1.le
    exact (by linarith : |(q.1 : ℝ) - (q.2 : ℝ)| ≤ |(q.1 : ℝ) - (q.2 : ℝ)| ^ r * 1).trans
      (mul_le_mul_of_nonneg_left (Real.one_le_rpow (hWf_ge1 q) (sub_pos.mpr hr_lt1).le)
        (Real.rpow_nonneg (abs_nonneg _) _))
  have hDr_init : Dr (x₀, x') ≤ 5 := by
    obtain ⟨h10, h11⟩ := coe_mem_Icc x₀; obtain ⟨h20, h21⟩ := coe_mem_Icc x'
    have hd_le1 : |(x₀ : ℝ) - (x' : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hr2 : Wf (x₀, x') ^ (1 - r) ≤ 5 :=
      (Real.rpow_le_rpow_of_exponent_le (hWf_ge1 (x₀, x')) (by linarith : 1 - r ≤ 1)).trans
        ((Real.rpow_one _).trans_le (hWf_le5 (x₀, x')))
    simpa using mul_le_mul (Real.rpow_le_one (abs_nonneg _) hd_le1 hr_pos.le) hr2
      (Real.rpow_nonneg (zero_le_one.trans (hWf_ge1 (x₀, x'))) _) zero_le_one
  have hexp_t : (∑ q, γ_t.real {q} * |(q.1 : ℝ) - (q.2 : ℝ)|) ≤ 5 * ρ_c ^ t :=
    (Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hpt_le_Dr q) measureReal_nonneg).trans
      ((kernel_pow_sum_le (coupledStepKernel c n) hρ_pos.le hone_step t (x₀, x')).trans
        ((mul_le_mul_of_nonneg_left hDr_init (pow_nonneg hρ_pos.le t)).trans_eq (mul_comm _ _)))
  exact htv_ne.trans (hmarkov.trans ((mul_le_mul_of_nonneg_left hexp_t (by positivity)).trans_eq
    (by ring)))
/-- Fast mixing when `c > cStar`: `τ(K_{c,n}) = O(log n)` as `n → ∞` (`Theorem 2`). -/
theorem tau_fast_mixing {c : ℝ} (hc : cStar < c) :
    (fun n : ℕ ↦ (tau (gibbsKernel c n) (gibbsStationary c n) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  obtain ⟨ρ_c, ⟨hρ_pos, hρ_lt1⟩, n_c, _, hgeom⟩ := exists_geometric_convergence hc
  let L : ℝ := -Real.log ρ_c; have hL_pos : 0 < L := neg_pos.mpr (Real.log_neg hρ_pos hρ_lt1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := (Real.log 20 / Real.log 2 + 1) / L + 1 / Real.log 2
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max n_c 2)] with n hn
  have hn_nc : n_c ≤ n := (le_max_left n_c 2).trans hn
  have hn_real_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right n_c 2).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_real_ge2
  let u : ℝ := Real.log (20 * (n : ℝ)) / L
  have hu_nn : 0 ≤ u := div_nonneg (Real.log_nonneg (by linarith)) hL_pos.le
  let t : ℕ := Nat.floor u + 1
  have hlt_quarter : 5 * (n : ℝ) * ρ_c ^ t < 1 / 4 := by
    have hmul := (div_lt_iff₀ hL_pos).mp (show u < (t : ℝ) by
      dsimp [t]; push_cast; exact Nat.lt_floor_add_one u)
    have hexp := Real.exp_lt_exp.mpr (show Real.log (20 * (n : ℝ)) + (t : ℝ) * Real.log ρ_c < 0 by
      dsimp [L] at hmul; linarith)
    rw [Real.exp_zero, Real.exp_add, Real.exp_log (by positivity), Real.exp_nat_mul,
      Real.exp_log hρ_pos] at hexp; linarith
  have ht_cast : (tau (gibbsKernel c n) (gibbsStationary c n) : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast (tau_def (gibbsKernel c n) (gibbsStationary c n) ▸
      mixingTime_le_of_forall_lt fun x ↦ (hgeom n hn_nc t x).trans_lt hlt_quarter)
  have ht_le_u : (t : ℝ) ≤ u + 1 := by dsimp [t]; push_cast; linarith [Nat.floor_le hu_nn]
  have h1_le : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogn_ge
  have h20 : Real.log 20 ≤ (Real.log 20 / Real.log 2) * Real.log (n : ℝ) :=
    (mul_le_mul_of_nonneg_left h1_le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 20))).trans'
      (mul_one _).symm.le |>.trans_eq (by ring)
  have hu_bound : u ≤ ((Real.log 20 / Real.log 2 + 1) / L) * Real.log (n : ℝ) := by
    dsimp [u]; rw [Real.log_mul (by norm_num) hn_pos.ne', div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hL_pos.le
  have hone_bound : 1 ≤ (1 / Real.log 2) * Real.log (n : ℝ) := by
    simpa [one_div, inv_mul_eq_div] using h1_le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (hlog2_pos.trans_le hlogn_ge)]
  dsimp only [C]; linarith

end Papers.arxiv_2410_08423
