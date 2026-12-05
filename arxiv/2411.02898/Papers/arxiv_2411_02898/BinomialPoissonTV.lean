module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamin Jung, "The connectivity and phase
   transition in inhomogeneous random graphs of finite types", arXiv:2411.02898,
   https://arxiv.org/abs/2411.02898. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2411_02898.BranchingProgeny

import PaperLib.Probability.SteinMethod.MultivariatePoisson
import TauCeti.MeasureTheory.Group.Convolution.Nat
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Type-Count Binomial Identities and Binomial–Poisson Total-Variation Bounds

Formalizes the finite-type vertex count helpers (`typeCounts*`), multi-type binomial expectation
and stochastic monotonicity identities (`sum_pi_bool_prod_eq_binomial_tsum`,
`tsum_pi_binomial_antitone_le`), product-measure total-variation bounds
(`abs_tsum_pi_measureReal_mul_sub_le`), the finite-`n` binomial offspring law (`binOffspring`), and
the quantitative finite-horizon `bpDieProb` perturbation bound
(`abs_bpDieProb_binOffspring_sub_poissonOffspring_le`).

## Source correspondence

Corresponds to `MultiGraph.tex` (`arXiv:2411.02898`) Section 3.2,
Step 4.
-/

public section

namespace Papers.arxiv_2411_02898

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Type counts, binomial-sum identities, and `Measure.pi` TV bounds -/

section FixedHorizonCoupling

/-- Type-count vector `l ↦ |(A ∩ typeSet n l)|` of a vertex subset `A`. -/
noncomputable def typeCounts (P : GraphModelParams) {n : ℕ} (A : Finset (P.Vertex n)) :
    Fin P.m → ℕ :=
  fun l ↦ (A ∩ P.typeSet n l).card

/-- Pointwise coordinate unfolding of `typeCounts`. -/
@[simp] theorem typeCounts_apply (P : GraphModelParams) {n : ℕ} (A : Finset (P.Vertex n))
    (l : Fin P.m) : typeCounts P A l = (A ∩ P.typeSet n l).card := by
  unfold typeCounts; rfl

theorem typeCounts_singleton (P : GraphModelParams) {n : ℕ} (x : P.Vertex n) :
    typeCounts P {x} = Pi.single x.type 1 := by
  ext l; dsimp only [typeCounts]
  by_cases hl : l = x.type
  · subst hl
    rw [Finset.singleton_inter_of_mem ((P.mem_typeSet_iff n x.type x).mpr rfl),
      Finset.card_singleton, Pi.single_eq_same]
  · have hnot : x ∉ P.typeSet n l := fun h ↦ hl ((P.mem_typeSet_iff n l x).mp h).symm
    simp [Finset.singleton_inter_of_notMem hnot, Pi.single_eq_of_ne hl]

theorem typeCounts_eq_zero_iff (P : GraphModelParams) {n : ℕ} (A : Finset (P.Vertex n)) :
    typeCounts P A = 0 ↔ A = ∅ := by
  constructor
  · intro h0; rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
    have hpos : 0 < typeCounts P A v.type := Finset.card_pos.mpr
      ⟨v, Finset.mem_inter.mpr ⟨hv, (P.mem_typeSet_iff n v.type v).mpr rfl⟩⟩
    rw [h0] at hpos; exact Nat.not_lt_zero 0 hpos
  · rintro rfl; ext l; simp [typeCounts]

theorem typeCounts_erase_union {P : GraphModelParams} {n : ℕ}
    {A B : Finset (P.Vertex n)} {v : P.Vertex n} (hv : v ∈ A) (hdisj : Disjoint A B) :
    typeCounts P ((A.erase v) ∪ B) = typeCounts P A - Pi.single v.type 1 + typeCounts P B := by
  classical
  ext l; simp only [typeCounts, Pi.add_apply, Pi.sub_apply, Finset.union_inter_distrib_right]
  rw [Finset.card_union_of_disjoint (hdisj.mono
    (Finset.inter_subset_left.trans (Finset.erase_subset _ _)) Finset.inter_subset_left)]
  congr 1; rw [show A.erase v ∩ P.typeSet n l = (A ∩ P.typeSet n l).erase v by ext y; simp]
  by_cases hl : l = v.type
  · subst hl
    rw [Finset.card_erase_of_mem
      (Finset.mem_inter.mpr ⟨hv, (P.mem_typeSet_iff n v.type v).mpr rfl⟩), Pi.single_eq_same]
  · have hvn : v ∉ A ∩ P.typeSet n l :=
      fun h ↦ hl ((P.mem_typeSet_iff n l v).mp (Finset.mem_inter.mp h).2).symm
    rw [Finset.erase_eq_of_notMem hvn, Pi.single_eq_of_ne hl, Nat.sub_zero]

theorem sum_bool_fun_eq_binomial {T : Type*} [Fintype T] [DecidableEq T]
    (q : unitInterval) (g : ℕ → ℝ) :
    ∑ b : (T → Bool), (∏ y : T, if b y then (q : ℝ) else 1 - (q : ℝ)) *
        g (Finset.univ.filter fun y : T ↦ b y = true).card =
      ∑' k : ℕ, (Bin(Fintype.card T, q)).real {k} * g k := by
  classical
  let e : (T → Bool) ≃ Finset T :=
    { toFun := fun b ↦ Finset.univ.filter fun y ↦ b y = true
      invFun := fun S y ↦ decide (y ∈ S)
      left_inv := fun b ↦ funext fun y ↦ by by_cases h : b y = true <;> simp [h]
      right_inv := fun S ↦ by ext y; simp }
  have hS_prod : ∀ S : Finset T, (∏ y : T, if e.symm S y then (q : ℝ) else 1 - (q : ℝ)) =
      (q : ℝ) ^ S.card * (1 - (q : ℝ)) ^ (Fintype.card T - S.card) := fun S ↦ by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter fun y : T ↦ e.symm S y = true) = S := by ext y; simp [e]
    have h2 : (Finset.univ.filter fun y : T ↦ ¬ e.symm S y = true).card =
        Fintype.card T - S.card := by
      rw [show (Finset.univ.filter fun y : T ↦ ¬ e.symm S y = true) = Finset.univ \ S by
        ext y; simp [e], Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
    rw [h1, h2]
  have hS_sum : ∀ S : Finset T, (∏ y : T, if e.symm S y then (q : ℝ) else 1 - (q : ℝ)) *
      g (Finset.univ.filter fun y : T ↦ e.symm S y = true).card =
      (q : ℝ) ^ S.card * (1 - (q : ℝ)) ^ (Fintype.card T - S.card) * g S.card := fun S ↦ by
    rw [hS_prod S, show (Finset.univ.filter fun y : T ↦ e.symm S y = true) = S by ext y; simp [e]]
  rw [← Equiv.sum_comp e.symm, Finset.sum_congr rfl fun S _ ↦ hS_sum S]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset T)))
    (t := Finset.Iic (Fintype.card T)) (g := fun S : Finset T ↦ S.card)
    (fun S _ ↦ Finset.mem_Iic.mpr (Finset.card_le_univ S))
    (fun S : Finset T ↦ (q : ℝ) ^ S.card * (1 - (q : ℝ)) ^ (Fintype.card T - S.card) * g S.card)]
  have hfib : ∀ k ∈ Finset.Iic (Fintype.card T),
      (∑ S ∈ (Finset.univ : Finset (Finset T)) with S.card = k,
        (q : ℝ) ^ S.card * (1 - (q : ℝ)) ^ (Fintype.card T - S.card) * g S.card) =
      (Bin(Fintype.card T, q)).real {k} * g k := fun k _ ↦ by
    rw [Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]),
      Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter (fun S : Finset T ↦ S.card = k)).card =
        (Finset.univ.powersetCard k : Finset (Finset T)).card from
        congrArg Finset.card (by ext S; simp [Finset.mem_powersetCard]),
      Finset.card_powersetCard, Finset.card_univ, binomial_real_singleton]; ring
  rw [Finset.sum_congr rfl hfib, eq_comm]
  exact tsum_eq_sum fun k hk ↦ by
    simp [binomial_real_singleton, Nat.choose_eq_zero_of_lt (not_le.mp (Finset.mem_Iic.not.mp hk))]

theorem sum_pi_bool_prod_eq_binomial_tsum :
    ∀ {m : ℕ} {T : Fin m → Type*} [∀ l, Fintype (T l)] [∀ l, DecidableEq (T l)]
      (q : Fin m → unitInterval) (g : (Fin m → ℕ) → ℝ),
      ∑ b : (∀ l : Fin m, T l → Bool),
          (∏ l : Fin m, ∏ y : T l, if b l y then (q l : ℝ) else 1 - (q l : ℝ)) *
            g (fun l ↦ (Finset.univ.filter fun y : T l ↦ b l y = true).card) =
        ∑' w : Fin m → ℕ, (∏ l : Fin m, (Bin(Fintype.card (T l), q l)).real {w l}) * g w
  | 0, _, _, _, _, g => by
    rw [Fintype.sum_unique, Fin.prod_univ_zero, one_mul, tsum_eq_single (0 : Fin 0 → ℕ)]
    · rw [Fin.prod_univ_zero, one_mul]; exact congrArg g (Subsingleton.elim _ _)
    · intro w hw; exact absurd (Subsingleton.elim w 0) hw
  | m + 1, T, _, _, q, g => by
    classical
    let eB : (∀ l : Fin (m + 1), T l → Bool) ≃ (T 0 → Bool) × (∀ l : Fin m, T l.succ → Bool) :=
      { toFun := fun b ↦ (b 0, fun l ↦ b l.succ), invFun := fun pr ↦ Fin.cons pr.1 pr.2,
        left_inv := fun _ ↦ funext (Fin.cases rfl fun _ ↦ rfl), right_inv := fun ⟨_, _⟩ ↦ rfl }
    let eW : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) :=
      { toFun := fun w ↦ (w 0, Fin.tail w), invFun := fun pr ↦ Fin.cons pr.1 pr.2,
        left_inv := Fin.cons_self_tail, right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Equiv.sum_comp eB.symm, Fintype.sum_prod_type]
    have hinner : ∀ b₀ : T 0 → Bool, ∑ tl : (∀ l : Fin m, T l.succ → Bool),
          (∏ l, ∏ y : T l, if eB.symm (b₀, tl) l y then (q l : ℝ) else 1 - (q l : ℝ)) *
            g (fun l ↦ (Finset.univ.filter fun y : T l ↦ eB.symm (b₀, tl) l y = true).card) =
          (∏ y : T 0, if b₀ y then (q 0 : ℝ) else 1 - (q 0 : ℝ)) * ∑' tlW : Fin m → ℕ,
            (∏ l : Fin m, (Bin(Fintype.card (T l.succ), q l.succ)).real {tlW l}) *
              g (Fin.cons (Finset.univ.filter fun y : T 0 ↦ b₀ y = true).card tlW) := fun b₀ ↦ by
      have hfac : ∀ tl, (∏ l, ∏ y : T l, if eB.symm (b₀, tl) l y then (q l : ℝ)
            else 1 - (q l : ℝ)) * g (fun l ↦ (Finset.univ.filter fun y : T l ↦
            eB.symm (b₀, tl) l y = true).card) =
          (∏ y : T 0, if b₀ y then (q 0 : ℝ) else 1 - (q 0 : ℝ)) *
            ((∏ l : Fin m, ∏ y : T l.succ, if tl l y then (q l.succ : ℝ) else 1 - (q l.succ : ℝ))
              * g (Fin.cons (Finset.univ.filter fun y : T 0 ↦ b₀ y = true).card
                (fun l ↦ (Finset.univ.filter fun y : T l.succ ↦ tl l y = true).card))) :=
        fun tl ↦ by
          have hcnt : (fun l ↦ (Finset.univ.filter fun y : T l ↦
              eB.symm (b₀, tl) l y = true).card) = Fin.cons
                (Finset.univ.filter fun y : T 0 ↦ b₀ y = true).card
                (fun l ↦ (Finset.univ.filter fun y : T l.succ ↦ tl l y = true).card) :=
            funext (Fin.cases rfl fun _ ↦ rfl)
          rw [Fin.prod_univ_succ, hcnt]
          dsimp only [eB, Equiv.coe_fn_symm_mk]
          simp only [Fin.cons_zero, Fin.cons_succ]
          ring
      simp_rw [hfac, ← Finset.mul_sum]
      rw [sum_pi_bool_prod_eq_binomial_tsum (fun l ↦ q l.succ)
        (fun tlW ↦ g (Fin.cons (Finset.univ.filter fun y : T 0 ↦ b₀ y = true).card tlW))]
    simp_rw [hinner]
    rw [sum_bool_fun_eq_binomial (q 0) (fun k ↦ ∑' tlW : Fin m → ℕ,
      (∏ l : Fin m, (Bin(Fintype.card (T l.succ), q l.succ)).real {tlW l}) * g (Fin.cons k tlW))]
    let suppW : Finset (ℕ × (Fin m → ℕ)) := Finset.Iic (Fintype.card (T 0)) ×ˢ
      Fintype.piFinset fun l : Fin m ↦ Finset.Iic (Fintype.card (T l.succ))
    have hsumm : Summable fun p : ℕ × (Fin m → ℕ) ↦ (Bin(Fintype.card (T 0), q 0)).real {p.1} *
        ((∏ l : Fin m, (Bin(Fintype.card (T l.succ), q l.succ)).real {p.2 l}) *
          g (Fin.cons p.1 p.2)) :=
      summable_of_ne_finset_zero (s := suppW) fun ⟨k, tl⟩ hp ↦ by
        simp only [suppW, Finset.mem_product, Finset.mem_Iic, Fintype.mem_piFinset, not_and,
          not_forall, not_le] at hp
        by_cases hk : k ≤ Fintype.card (T 0)
        · obtain ⟨l, hl⟩ := hp hk
          rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [binomial_real_singleton,
            Nat.choose_eq_zero_of_lt hl]), zero_mul, mul_zero]
        · rw [show (Bin(Fintype.card (T 0), q 0)).real {k} = 0 by
            simp [binomial_real_singleton, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hk)],
            zero_mul]
    simp_rw [← tsum_mul_left]
    rw [← hsumm.tsum_prod' (fun b ↦ hsumm.comp_injective (Prod.mk_right_injective b)), ← eW.tsum_eq]
    refine tsum_congr fun w ↦ ?_
    simp only [eW, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.tail]; rw [Fin.cons_self_tail w]; ring

theorem measureReal_pi_singleton_nat {m : ℕ} (μ : Fin m → Measure ℕ)
    [∀ l, IsProbabilityMeasure (μ l)] (w : Fin m → ℕ) :
    (Measure.pi μ).real {w} = ∏ l : Fin m, (μ l).real {w l} := by
  rw [measureReal_def, show ({w} : Set (Fin m → ℕ)) = Set.pi Set.univ fun l ↦ {w l} by
    ext x; simp [funext_iff], Measure.pi_pi, ENNReal.toReal_prod]
  rfl

theorem summable_pi_measureReal_singleton {m : ℕ} (μ : Fin m → Measure ℕ)
    [∀ l, IsProbabilityMeasure (μ l)] :
    Summable fun w : Fin m → ℕ ↦ ∏ l : Fin m, (μ l).real {w l} := by
  refine summable_of_sum_le (c := 1)
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg) fun s ↦ ?_
  simp_rw [← measureReal_pi_singleton_nat μ]
  rw [← measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
    fun _ _ ↦ measurableSet_singleton _]
  exact measureReal_le_one

theorem tsum_abs_pi_measureReal_sub_le {m : ℕ} (μ ν : Fin m → Measure ℕ)
    [∀ l, IsProbabilityMeasure (μ l)] [∀ l, IsProbabilityMeasure (ν l)] :
    ∑' w : Fin m → ℕ, |∏ l : Fin m, (μ l).real {w l} - ∏ l : Fin m, (ν l).real {w l}| ≤
      ∑ l : Fin m, tvDist (μ l) (ν l) := by
  simp_rw [← measureReal_pi_singleton_nat, ← tvDist_eq_tsum_abs_singleton]
  exact tvDist_pi_le μ ν

theorem abs_tsum_pi_measureReal_mul_sub_le {m : ℕ} (μ ν : Fin m → Measure ℕ)
    [∀ l, IsProbabilityMeasure (μ l)] [∀ l, IsProbabilityMeasure (ν l)]
    (f : (Fin m → ℕ) → ℝ) (hf : ∀ w, |f w| ≤ 1) :
    |∑' w : Fin m → ℕ, (∏ l : Fin m, (μ l).real {w l}) * f w -
      ∑' w : Fin m → ℕ, (∏ l : Fin m, (ν l).real {w l}) * f w| ≤
      ∑ l : Fin m, tvDist (μ l) (ν l) := by
  have hμ := summable_pi_measureReal_singleton μ
  have hν := summable_pi_measureReal_singleton ν
  have hμf : Summable fun w : Fin m → ℕ ↦ (∏ l, (μ l).real {w l}) * f w :=
    hμ.of_norm_bounded fun w ↦ by
      have hp : 0 ≤ ∏ l, (μ l).real {w l} := Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
      exact mul_le_of_le_one_right hp (hf w)
  have hνf : Summable fun w : Fin m → ℕ ↦ (∏ l, (ν l).real {w l}) * f w :=
    hν.of_norm_bounded fun w ↦ by
      have hp : 0 ≤ ∏ l, (ν l).real {w l} := Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
      exact mul_le_of_le_one_right hp (hf w)
  rw [← hμf.tsum_sub hνf]
  have hsn : Summable fun w ↦ ‖(∏ l, (μ l).real {w l}) * f w - (∏ l, (ν l).real {w l}) * f w‖ :=
    (hμf.sub hνf).norm
  refine ((norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (fun w ↦ ?_)
    (hμ.sub hν).abs)).trans (tsum_abs_pi_measureReal_sub_le μ ν)
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf w)

end FixedHorizonCoupling

/-! ### 2. Binomial–Poisson Total-Variation Bounds for Offspring Laws -/

section BinomialPoissonTV

/-- Finite-`n` binomial multi-type offspring distribution with `Bin(|V^(l)|, clamp(c_{kl} λ / n))`
independent coordinates. -/
@[expose] noncomputable def binOffspring (P : GraphModelParams) (lam : ℝ) (n : ℕ) (k : Fin P.m) :
    PMF (Fin P.m → ℕ) :=
  piPMF fun l ↦ (Bin(P.typeCard n l, clampedProb (P.c k l * (lam / n)))).toPMF

/-- Unfolding formula for `binOffspring`. -/
theorem binOffspring_def (P : GraphModelParams) (lam : ℝ) (n : ℕ) (k : Fin P.m) :
    binOffspring P lam n k =
      piPMF fun l ↦ (Bin(P.typeCard n l, clampedProb (P.c k l * (lam / n)))).toPMF := rfl

theorem binOffspring_toReal (P : GraphModelParams) (lam : ℝ) (n : ℕ) (k : Fin P.m)
    (w : Fin P.m → ℕ) :
    (binOffspring P lam n k w).toReal =
      ∏ l : Fin P.m, (Bin(P.typeCard n l, clampedProb (P.c k l * (lam / n)))).real {w l} := by
  simp [binOffspring, ENNReal.toReal_prod]; rfl

theorem poissonOffspring_toReal {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l, 0 ≤ M k l) (k : Fin m) (w : Fin m → ℕ) :
    (poissonOffspring M hM k w).toReal =
      ∏ l : Fin m, (poissonMeasure (NNReal.mk (M k l) (hM k l))).real {w l} := by
  simp [poissonOffspring_apply, ENNReal.toReal_prod, measureReal_def]

private lemma binomial_succ (N : ℕ) (q : unitInterval) :
    Bin(N + 1, q) = Bin(N, q) ∗ Bin(1, q) := by
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  have hconv : (Bin(N, q) ∗ Bin(1, q)).real {k} =
      ∑ j ∈ Finset.range (k + 1), Bin(N, q).real {j} * Bin(1, q).real {k - j} := by
    rw [measureReal_def, Measure.conv_apply_singleton_nat, ENNReal.toReal_sum fun _ _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ENNReal.toReal_mul]; rfl
  rw [hconv]
  cases k with
  | zero => simp [binomial_real_singleton, pow_succ]
  | succ k =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj ↦ by
      have hge : 2 ≤ k + 1 - j := by have := Finset.mem_range.mp hj; omega
      rw [binomial_real_singleton 1 (k + 1 - j) q, Nat.choose_eq_zero_of_lt hge]; simp),
      zero_add, Nat.sub_self, show k + 1 - k = 1 by omega,
      binomial_real_singleton (N + 1) (k + 1), binomial_real_singleton N k,
      binomial_real_singleton N (k + 1), binomial_real_zero 1 q, binomial_real_self 1 q, pow_one]
    rcases lt_trichotomy k N with hkN | hEq | hNk
    · rw [show N + 1 - (k + 1) = N - k by omega, show N - k = N - (k + 1) + 1 by omega,
        pow_succ, Nat.choose_succ_succ N k]; push_cast; ring
    · rw [hEq, Nat.sub_self, Nat.sub_self, Nat.choose_self, Nat.choose_self,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self N)]
      simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one, pow_succ]; ring
    · rw [Nat.choose_eq_zero_of_lt hNk, Nat.choose_eq_zero_of_lt (by omega : N < k + 1),
        Nat.choose_eq_zero_of_lt (by omega : N + 1 < k + 1)]; simp

private lemma binomial_add (a b : ℕ) (q : unitInterval) :
    Bin(a + b, q) = Bin(a, q) ∗ Bin(b, q) := by
  induction b with
  | zero => rw [add_zero, binomial_zero, Measure.conv_dirac_zero]
  | succ b ih => rw [← add_assoc, binomial_succ, ih, Measure.conv_assoc, ← binomial_succ]

private lemma tvDist_binomial_one_poissonMeasure_le (q : unitInterval) :
    tvDist Bin(1, q) (poissonMeasure (NNReal.mk (q : ℝ) q.2.1)) ≤ 2 * (q : ℝ) ^ 2 := by
  set r : ℝ≥0 := NNReal.mk (q : ℝ) q.2.1
  have hsum : Summable fun k : ℕ ↦ |Bin(1, q).real {k} - (poissonMeasure r).real {k}| :=
    summable_abs_measureReal_singleton_sub
  rw [tvDist_eq_tsum_abs_singleton, ← hsum.sum_add_tsum_nat_add 2, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h0 : |Bin(1, q).real {0} - (poissonMeasure r).real {0}| =
      Real.exp (-(q : ℝ)) - (1 - (q : ℝ)) := by
    rw [binomial_real_zero, pow_one, poissonMeasure_real_singleton]
    simp only [r, NNReal.coe_mk, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.add_one_le_exp (-(q : ℝ))])]
  have h1 : |Bin(1, q).real {1} - (poissonMeasure r).real {1}| =
      (q : ℝ) - Real.exp (-(q : ℝ)) * (q : ℝ) := by
    rw [binomial_real_self, pow_one, poissonMeasure_real_singleton]
    simp only [r, NNReal.coe_mk, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    exact abs_of_nonneg (sub_nonneg.mpr
      (mul_le_of_le_one_left q.2.1 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr q.2.1))))
  have htail : ∑' k : ℕ, |Bin(1, q).real {k + 2} - (poissonMeasure r).real {k + 2}| =
      1 - Real.exp (-(q : ℝ)) - Real.exp (-(q : ℝ)) * (q : ℝ) := by
    have hp_has : HasSum (fun k : ℕ ↦ (poissonMeasure r).real {k}) 1 :=
      (hasSum_one_poissonMeasure r).congr_fun fun k ↦ poissonMeasure_real_singleton r k
    have hsplit := hp_has.summable.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, hp_has.tsum_eq] at hsplit
    have hEq : (fun k : ℕ ↦ |Bin(1, q).real {k + 2} - (poissonMeasure r).real {k + 2}|) =
        fun k ↦ (poissonMeasure r).real {k + 2} := funext fun k ↦ by
      rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (by omega)]
      simp [abs_of_nonneg measureReal_nonneg]
    have h0' : (poissonMeasure r).real {0} = Real.exp (-(q : ℝ)) := by
      simp [r, poissonMeasure_real_singleton]
    have h1' : (poissonMeasure r).real {1} = Real.exp (-(q : ℝ)) * (q : ℝ) := by
      simp [r, poissonMeasure_real_singleton]
    rw [hEq]; linarith
  rw [h0, h1, htail]
  have hexp : 1 - Real.exp (-(q : ℝ)) ≤ (q : ℝ) := by linarith [Real.add_one_le_exp (-(q : ℝ))]
  nlinarith [q.2.1]

private lemma tvDist_binomial_poissonMeasure_le (N : ℕ) (q : unitInterval) :
    tvDist Bin(N, q) (poissonMeasure (NNReal.mk ((N : ℝ) * (q : ℝ))
      (mul_nonneg (Nat.cast_nonneg N) q.2.1))) ≤ 2 * (N : ℝ) * (q : ℝ) ^ 2 := by
  induction N with
  | zero =>
    have hz : NNReal.mk (((0 : ℕ) : ℝ) * (q : ℝ)) (mul_nonneg (Nat.cast_nonneg 0) q.2.1) = 0 := by
      ext; simp
    rw [hz, binomial_zero, TauCeti.Probability.poissonMeasure_zero, tvDist_self]; norm_num
  | succ N ih =>
    let rN : ℝ≥0 := NNReal.mk ((N : ℝ) * (q : ℝ)) (mul_nonneg (Nat.cast_nonneg N) q.2.1)
    let r1 : ℝ≥0 := NNReal.mk (q : ℝ) q.2.1
    have hpois : poissonMeasure (NNReal.mk (((N + 1 : ℕ) : ℝ) * (q : ℝ))
          (mul_nonneg (Nat.cast_nonneg (N + 1)) q.2.1)) =
        poissonMeasure rN ∗ poissonMeasure r1 := by
      rw [poissonMeasure_conv_poissonMeasure]; congr 1; ext
      simp only [rN, r1, NNReal.coe_add, NNReal.coe_mk]; push_cast; ring
    rw [binomial_succ, hpois]
    have h1 := tvDist_binomial_one_poissonMeasure_le q
    refine (tvDist_conv_le Bin(N, q) (poissonMeasure rN) Bin(1, q) (poissonMeasure r1)).trans ?_
    push_cast; linarith

theorem tvDist_binomial_sub_binomial_le {M N : ℕ} (hMN : M ≤ N) (q : unitInterval) :
    tvDist Bin(M, q) Bin(N, q) ≤ 2 * ((N - M : ℕ) : ℝ) * (q : ℝ) := by
  have hN : Bin(N, q) = Bin(M, q) ∗ Bin(N - M, q) := by
    rw [← binomial_add, Nat.add_sub_of_le hMN]
  have hM : Bin(M, q) = Bin(M, q) ∗ Measure.dirac 0 := (Measure.conv_dirac_zero _).symm
  calc tvDist Bin(M, q) Bin(N, q)
      = tvDist (Bin(M, q) ∗ Measure.dirac 0) (Bin(M, q) ∗ Bin(N - M, q)) := by
        conv_lhs => rw [hM, hN]
    _ ≤ tvDist Bin(M, q) Bin(M, q) + tvDist (Measure.dirac 0) Bin(N - M, q) :=
        tvDist_conv_le _ _ _ _
    _ = 2 * (1 - (1 - (q : ℝ)) ^ (N - M)) := by
        rw [tvDist_self, zero_add, tvDist_dirac_left, binomial_real_zero]
    _ ≤ 2 * ((N - M : ℕ) : ℝ) * (q : ℝ) := by
        have hpow := one_add_mul_le_pow (by linarith [q.2.2] : (-2 : ℝ) ≤ -(q : ℝ)) (N - M)
        rw [← sub_eq_add_neg, mul_neg] at hpow; linarith

private lemma tsum_binomial_eq_integral (N : ℕ) (q : unitInterval) (g : ℕ → ℝ) :
    ∑' k : ℕ, Bin(N, q).real {k} * g k = ∫ x, g x ∂Bin(N, q) := by
  rw [integral_binomial, tsum_eq_sum (s := Finset.Iic N) fun k hk ↦ by
    simp [binomial_real_singleton, Nat.choose_eq_zero_of_lt (by simpa using hk)]]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [binomial_real_singleton]; rfl

private lemma tsum_binomial_antitone_le {M N : ℕ} (hMN : M ≤ N) (q : unitInterval)
    (g : ℕ → ℝ) (hg : ∀ x y : ℕ, x ≤ y → g y ≤ g x) :
    ∑' k : ℕ, Bin(N, q).real {k} * g k ≤ ∑' k : ℕ, Bin(M, q).real {k} * g k := by
  rw [tsum_binomial_eq_integral, tsum_binomial_eq_integral, ← Nat.add_sub_of_le hMN, binomial_add]
  have hint : Integrable g (Bin(M, q) ∗ Bin(N - M, q)) := by
    rw [← binomial_add]; exact integrable_binomial g
  have hint_prod : Integrable (fun p : ℕ × ℕ ↦ g (p.1 + p.2)) (Bin(M, q).prod Bin(N - M, q)) :=
    (integrable_map_measure .of_discrete .of_discrete).mp hint
  rw [Measure.conv, integral_map .of_discrete .of_discrete, integral_prod _ hint_prod]
  refine integral_mono (integrable_binomial _) (integrable_binomial _) fun x ↦ ?_
  rw [← show ∫ _y : ℕ, g x ∂Bin(N - M, q) = g x by simp]
  exact integral_mono (integrable_binomial _) (integrable_binomial _) fun y ↦ hg x (x + y)
    (Nat.le_add_right x y)

private lemma summable_pi_binomial {m : ℕ} (K : Fin m → ℕ) (q : Fin m → unitInterval)
    (f : (Fin m → ℕ) → ℝ) :
    Summable fun w : Fin m → ℕ ↦ (∏ l, Bin(K l, q l).real {w l}) * f w :=
  summable_of_ne_finset_zero (s := Fintype.piFinset fun l ↦ Finset.Iic (K l)) fun w hw ↦ by
    simp only [Fintype.mem_piFinset, Finset.mem_Iic, not_forall, not_le] at hw
    obtain ⟨l, hl⟩ := hw
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [binomial_real_singleton,
      Nat.choose_eq_zero_of_lt hl]), zero_mul]

private lemma tsum_pi_binomial_succ {m : ℕ} (K : Fin (m + 1) → ℕ) (q : Fin (m + 1) → unitInterval)
    (f : (Fin (m + 1) → ℕ) → ℝ) :
    ∑' w : Fin (m + 1) → ℕ, (∏ l, Bin(K l, q l).real {w l}) * f w =
      ∑' hd : ℕ, Bin(K 0, q 0).real {hd} * ∑' tl : Fin m → ℕ,
        (∏ l, Bin(K l.succ, q l.succ).real {tl l}) * f (Fin.cons hd tl) := by
  let eW : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) :=
    { toFun := fun pr ↦ Fin.cons pr.1 pr.2, invFun := fun w ↦ (w 0, Fin.tail w),
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := Fin.cons_self_tail }
  let supp : Finset (ℕ × (Fin m → ℕ)) :=
    Finset.Iic (K 0) ×ˢ Fintype.piFinset fun l : Fin m ↦ Finset.Iic (K l.succ)
  have hs : Summable fun p : ℕ × (Fin m → ℕ) ↦ Bin(K 0, q 0).real {p.1} *
      ((∏ l : Fin m, Bin(K l.succ, q l.succ).real {p.2 l}) * f (Fin.cons p.1 p.2)) :=
    summable_of_ne_finset_zero (s := supp) fun ⟨k, tl⟩ hp ↦ by
      simp only [supp, Finset.mem_product, Finset.mem_Iic, Fintype.mem_piFinset, not_and,
        not_forall, not_le] at hp
      by_cases hk : k ≤ K 0
      · obtain ⟨l, hl⟩ := hp hk
        rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [binomial_real_singleton,
          Nat.choose_eq_zero_of_lt hl]), zero_mul, mul_zero]
      · rw [show Bin(K 0, q 0).real {k} = 0 by
          simp [binomial_real_singleton, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hk)], zero_mul]
  have heq : ∀ p : ℕ × (Fin m → ℕ), (∏ l, Bin(K l, q l).real {eW p l}) * f (eW p) =
      Bin(K 0, q 0).real {p.1} *
        ((∏ l, Bin(K l.succ, q l.succ).real {p.2 l}) * f (Fin.cons p.1 p.2)) := fun ⟨hd, tl⟩ ↦ by
    simp only [eW, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring
  rw [← eW.tsum_eq]; simp_rw [← tsum_mul_left]
  rw [← hs.tsum_prod' (fun b ↦ hs.comp_injective (Prod.mk_right_injective b))]
  exact tsum_congr heq

theorem tsum_pi_binomial_antitone_le :
    ∀ {m : ℕ} (M N : Fin m → ℕ), (∀ l, M l ≤ N l) → (q : Fin m → unitInterval) →
      (f : (Fin m → ℕ) → ℝ) → (∀ w₁ w₂, w₁ ≤ w₂ → f w₂ ≤ f w₁) →
      ∑' w : Fin m → ℕ, (∏ l : Fin m, Bin(N l, q l).real {w l}) * f w ≤
        ∑' w : Fin m → ℕ, (∏ l : Fin m, Bin(M l, q l).real {w l}) * f w
  | 0, _, _, _, _, f, _ => by
    rw [tsum_eq_single (0 : Fin 0 → ℕ) (fun w hw ↦ absurd (Subsingleton.elim w 0) hw),
      tsum_eq_single (0 : Fin 0 → ℕ) (fun w hw ↦ absurd (Subsingleton.elim w 0) hw)]; simp
  | m + 1, M, N, hMN, q, f, hf => by
    let G : (Fin m → ℕ) → ℕ → ℝ := fun K hd ↦
      ∑' tl : Fin m → ℕ, (∏ l : Fin m, Bin(K l, q l.succ).real {tl l}) * f (Fin.cons hd tl)
    have hstep1 : ∑' hd : ℕ, Bin(N 0, q 0).real {hd} * G (fun l ↦ N l.succ) hd ≤
        ∑' hd : ℕ, Bin(M 0, q 0).real {hd} * G (fun l ↦ N l.succ) hd :=
      tsum_binomial_antitone_le (hMN 0) (q 0) (G (fun l ↦ N l.succ)) fun hd₁ hd₂ h12 ↦
        (summable_pi_binomial _ _ _).tsum_le_tsum (fun tl ↦ mul_le_mul_of_nonneg_left
          (hf _ _ (Fin.cases h12 fun _ ↦ le_rfl)) (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg))
          (summable_pi_binomial _ _ _)
    have hstep2 : ∑' hd : ℕ, Bin(M 0, q 0).real {hd} * G (fun l ↦ N l.succ) hd ≤
        ∑' hd : ℕ, Bin(M 0, q 0).real {hd} * G (fun l ↦ M l.succ) hd :=
      have hsum : ∀ H : ℕ → ℝ, Summable fun hd : ℕ ↦ Bin(M 0, q 0).real {hd} * H hd := fun H ↦
        summable_of_ne_finset_zero (s := Finset.Iic (M 0)) fun hd hhd ↦ by
          simp [binomial_real_singleton,
            Nat.choose_eq_zero_of_lt (not_le.mp (Finset.mem_Iic.not.mp hhd))]
      (hsum _).tsum_le_tsum (fun hd ↦ mul_le_mul_of_nonneg_left
        (tsum_pi_binomial_antitone_le (fun l ↦ M l.succ) (fun l ↦ N l.succ)
          (fun l ↦ hMN l.succ) (fun l ↦ q l.succ) (fun tl ↦ f (Fin.cons hd tl))
          (fun _ _ htl ↦ hf _ _ (Fin.cases le_rfl htl))) measureReal_nonneg) (hsum _)
    rw [tsum_pi_binomial_succ N, tsum_pi_binomial_succ M]; exact hstep1.trans hstep2

/-- Maximum entry of the symmetric interaction matrix `P.c`. -/
@[expose] noncomputable def maxC (P : GraphModelParams) : ℝ :=
  Finset.univ.sup' P.univ_nonempty fun k ↦ Finset.univ.sup' P.univ_nonempty fun l ↦ P.c k l

/-- Unfolding formula for `maxC`. -/
theorem maxC_def (P : GraphModelParams) :
    maxC P = Finset.univ.sup' P.univ_nonempty fun k ↦
      Finset.univ.sup' P.univ_nonempty fun l ↦ P.c k l := rfl

theorem le_maxC (P : GraphModelParams) (k l : Fin P.m) : P.c k l ≤ maxC P :=
  (Finset.le_sup' (fun j ↦ P.c k j) (Finset.mem_univ l)).trans
    (Finset.le_sup' (fun i ↦ Finset.univ.sup' P.univ_nonempty fun j ↦ P.c i j)
      (Finset.mem_univ k))

theorem maxC_nonneg (P : GraphModelParams) : 0 ≤ maxC P :=
  (P.hc_nonneg ⟨0, P.hm⟩ ⟨0, P.hm⟩).trans (le_maxC P ⟨0, P.hm⟩ ⟨0, P.hm⟩)

/-- Total-variation perturbation bound between `binOffspring P lam n` and the limiting
Poisson offspring law `poissonOffspring (lam • P.lambdaMatrix)`. -/
theorem abs_bpDieProb_binOffspring_sub_poissonOffspring_le (P : GraphModelParams)
    {lam : ℝ} (hlam : 0 ≤ lam) {n : ℕ} (hn : 0 < n) (hbound : maxC P * lam ≤ (n : ℝ))
    (r : ℕ) (z : Fin P.m → ℕ) :
    |bpDieProb (binOffspring P lam n) r z -
        bpDieProb (poissonOffspring (lam • P.lambdaMatrix)
          fun i j ↦ mul_nonneg hlam (P.lambdaMatrix_nonneg i j)) r z| ≤
      (r : ℝ) * ((2 / (n : ℝ)) *
        ∑ l : Fin P.m, (P.a l * (maxC P * lam) ^ 2 + maxC P * lam)) := by
  let hM : ∀ i j, 0 ≤ (lam • P.lambdaMatrix) i j :=
    fun i j ↦ mul_nonneg hlam (P.lambdaMatrix_nonneg i j)
  let B : ℝ := (2 / (n : ℝ)) * ∑ l : Fin P.m, (P.a l * (maxC P * lam) ^ 2 + maxC P * lam)
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB0 : 0 ≤ B := mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ ↦
    add_nonneg (mul_nonneg (P.ha l).le (sq_nonneg _)) (mul_nonneg (maxC_nonneg P) hlam))
  refine abs_bpDieProb_sub_le (binOffspring P lam n) (poissonOffspring (lam • P.lambdaMatrix) hM)
    r z hB0 fun k ↦ ?_
  simp_rw [binOffspring_toReal, poissonOffspring_toReal]
  refine (tsum_abs_pi_measureReal_sub_le
    (fun l ↦ Bin(P.typeCard n l, clampedProb (P.c k l * (lam / n))))
    (fun l ↦ poissonMeasure (NNReal.mk ((lam • P.lambdaMatrix) k l) (hM k l)))).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
  let q : unitInterval := clampedProb (P.c k l * (lam / n))
  let rPo : ℝ≥0 := NNReal.mk ((lam • P.lambdaMatrix) k l) (hM k l)
  let rMid : ℝ≥0 := NNReal.mk ((P.typeCard n l : ℝ) * (q : ℝ))
    (mul_nonneg (Nat.cast_nonneg _) q.2.1)
  have hq_eq : (q : ℝ) = P.c k l * (lam / n) := clampedProb_eq_of_mem_Icc
    ⟨mul_nonneg (P.hc_nonneg k l) (div_nonneg hlam hnr.le), by
      rw [mul_div_assoc', div_le_one hnr]
      exact (mul_le_mul_of_nonneg_right (le_maxC P k l) hlam).trans hbound⟩
  have hcard_le : (P.typeCard n l : ℝ) ≤ P.a l * n :=
    Nat.floor_le (mul_nonneg (P.ha l).le hnr.le)
  have h1 : tvDist Bin(P.typeCard n l, q) (poissonMeasure rMid) ≤
      (2 / (n : ℝ)) * (P.a l * (maxC P * lam) ^ 2) := by
    refine (tvDist_binomial_poissonMeasure_le (P.typeCard n l) q).trans ?_
    have hsq : (q : ℝ) ^ 2 ≤ (maxC P * (lam / n)) ^ 2 := pow_le_pow_left₀ q.2.1
      (hq_eq ▸ mul_le_mul_of_nonneg_right (le_maxC P k l) (div_nonneg hlam hnr.le)) 2
    calc 2 * (P.typeCard n l : ℝ) * (q : ℝ) ^ 2
        ≤ 2 * (P.a l * (n : ℝ)) * (maxC P * (lam / n)) ^ 2 := by
          gcongr; exact mul_nonneg (by norm_num) (mul_nonneg (P.ha l).le hnr.le)
      _ = (2 / (n : ℝ)) * (P.a l * (maxC P * lam) ^ 2) := by field_simp [hnr.ne']
  have h2 : tvDist (poissonMeasure rMid) (poissonMeasure rPo) ≤
      (2 / (n : ℝ)) * (maxC P * lam) := by
    refine (ProbabilityTheory.tvDist_poissonMeasure_le rMid rPo).trans ?_
    have hrPo : (rPo : ℝ) = (P.a l * (n : ℝ)) * (P.c k l * (lam / n)) := by
      simp only [rPo, NNReal.coe_mk, Matrix.smul_apply, smul_eq_mul,
        GraphModelParams.lambdaMatrix_apply]
      field_simp [hnr.ne']
    have hdiff : |(rMid : ℝ) - (rPo : ℝ)| =
        (P.a l * (n : ℝ) - (P.typeCard n l : ℝ)) * (P.c k l * (lam / n)) := by
      have hrle : (rMid : ℝ) ≤ (rPo : ℝ) := by
        rw [hrPo]; change (P.typeCard n l : ℝ) * (q : ℝ) ≤ _; rw [hq_eq]
        exact mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (P.hc_nonneg k l)
          (div_nonneg hlam hnr.le))
      rw [abs_of_nonpos (sub_nonpos.mpr hrle), neg_sub, hrPo]
      change _ - (P.typeCard n l : ℝ) * (q : ℝ) = _; rw [hq_eq]; ring
    have hgap : P.a l * (n : ℝ) - (P.typeCard n l : ℝ) ≤ 1 := by
      have hlt := Nat.lt_floor_add_one (P.a l * (n : ℝ))
      rw [← GraphModelParams.typeCard_def] at hlt
      exact sub_le_iff_le_add'.mpr hlt.le
    have hc_le : P.c k l * (lam / n) ≤ maxC P * (lam / n) :=
      mul_le_mul_of_nonneg_right (le_maxC P k l) (div_nonneg hlam hnr.le)
    rw [hdiff]
    calc 2 * ((P.a l * (n : ℝ) - (P.typeCard n l : ℝ)) * (P.c k l * (lam / n)))
        ≤ 2 * (1 * (maxC P * (lam / n))) := by
          gcongr; exact mul_nonneg (P.hc_nonneg k l) (div_nonneg hlam hnr.le)
      _ = (2 / (n : ℝ)) * (maxC P * lam) := by ring
  exact (tvDist_triangle _ _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end BinomialPoissonTV

end Papers.arxiv_2411_02898
