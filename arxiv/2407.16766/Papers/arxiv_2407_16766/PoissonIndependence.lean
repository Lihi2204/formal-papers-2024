module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carles Cardó, "A note on the probability of a groupoid having deficient sets", arXiv:2407.16766
(v1, 2024-07-23), https://arxiv.org/abs/2407.16766v1. Original paper copyright (c) 2024 Carles
Cardó,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/


public import Papers.arxiv_2407_16766.MainTheorem

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Poisson(1/2) Marginals, Mutual Asymptotic Independence, and Cauchy Product

Formalizes the Poisson$(1/2)$ marginal laws, mutual asymptotic independence, and Cauchy-product
convolution in `anotedef.tex` (`arXiv:2407.16766v1`, 2024-07-23)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_16766.typeVectorIntersectionSum`,
  `Papers.arxiv_2407_16766.typeVectorIntersectionSum_def`,
  `Papers.arxiv_2407_16766.typeVectorIntersectionSum_eq_sum_config`,
  `Papers.arxiv_2407_16766.tendsto_typeVectorIntersectionSum_eq`:
  joint factorial moments for proper deficient 2-set type counts and their convergence to
  $\prod_{t=0}^6 \frac{(1/2)^{r(t)}}{r(t)!}$.
- `Papers.arxiv_2407_16766.tendsto_probReal_joint_countProperType_eq`,
  `Papers.arxiv_2407_16766.tendsto_probReal_countProperType_eq`,
  `Papers.arxiv_2407_16766.tendsto_probReal_countProperType_pos`,
  `Papers.arxiv_2407_16766.tendsto_probReal_joint_eq_prod_marginals`:
  joint and marginal Poisson$(1/2)$ limits of $(X_{1, n}, \dots, X_{7, n})$, single proper-type
  existence probability $\lim_{n \to \infty} \Pr(X_{t+1, n} \ge 1) = 1 - \frac{1}{\sqrt{e}}$,
  and mutual asymptotic independence.
- `Papers.arxiv_2407_16766.cauchyProduct_poisson_half`,
  `Papers.arxiv_2407_16766.cauchyProduct_seven_poisson_half`,
  `Papers.arxiv_2407_16766.tendsto_probReal_sum_proper_eq`,
  `Papers.arxiv_2407_16766.tendsto_probReal_countDeficientTwo_eq`:
  $r$-fold and $7$-fold Cauchy product convolution of Poisson$(1/2)$ distributions and the
  resulting Poisson$(7/2)$ limiting distribution of $\sum_{t=0}^6 X_{t+1, n}$ and $X_n$.

## Source correspondence

Source file: `anotedef.tex` (`arXiv:2407.16766v1`):
- Section 1, lines 143--144 and Observation (i) line 152:
  `tendsto_probReal_sum_proper_eq`, `tendsto_probReal_countDeficientTwo_eq`.
- Section 2, paragraph after Theorem 2.11 (lines 315--316):
  `typeVectorIntersectionSum`, `typeVectorIntersectionSum_eq_sum_config`,
  `tendsto_typeVectorIntersectionSum_eq`, `tendsto_probReal_joint_countProperType_eq`,
  `cauchyProduct_poisson_half`, `cauchyProduct_seven_poisson_half`,
  `tendsto_probReal_countProperType_eq`, `tendsto_probReal_countProperType_pos`,
  `tendsto_probReal_joint_eq_prod_marginals`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_16766

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Nat

section PoissonIndependence

private lemma tendsto_finset_prod_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma tendsto_choose_div_pow_local (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.choose m : ℝ) / (n : ℝ) ^ m) atTop (𝓝 (1 / (m ! : ℝ))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp
  · have h1 : Tendsto (fun n : ℕ ↦ 1 - ((m : ℝ) - 1) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    have hbase : Tendsto (fun n : ℕ ↦ ((1 - ((m : ℝ) - 1) / (n : ℝ)) ^ m) / (m ! : ℝ))
        atTop (𝓝 (1 / (m ! : ℝ))) := by simpa using ((h1.pow m).div_const (m ! : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbase tendsto_const_nhds
      (eventually_atTop.mpr ⟨m + 1, fun n hn ↦ ?_⟩)
      (eventually_atTop.mpr ⟨m + 1, fun n hn ↦ ?_⟩)
    · have hnpos : 0 < n := by omega
      have hn0 : (0 : ℝ) < n := by positivity
      have hpow : (((n + 1 - m : ℕ) ^ m : ℕ) : ℝ) / (m ! : ℝ) ≤ (n.choose m : ℝ) := by
        simpa using (Nat.pow_le_choose (α := ℝ) m n)
      rw [div_le_iff₀ (by positivity)] at hpow
      have hcast : ((n + 1 - m : ℕ) : ℝ) = (n : ℝ) * (1 - ((m : ℝ) - 1) / (n : ℝ)) := by
        rw [Nat.cast_sub (by omega : m ≤ n + 1), Nat.cast_add, Nat.cast_one]
        field_simp [hn0.ne']; ring
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc ((1 - ((m : ℝ) - 1) / (n : ℝ)) ^ m) * (n : ℝ) ^ m
          = (((n : ℝ) * (1 - ((m : ℝ) - 1) / (n : ℝ))) ^ m) := by rw [mul_pow]; ring
        _ = ((n + 1 - m : ℕ) : ℝ) ^ m := by rw [← hcast]
        _ ≤ (n.choose m : ℝ) * (m ! : ℝ) := by simpa using hpow
    · have hnpos : 0 < n := by omega
      have hup : (n.choose m : ℝ) ≤ (n : ℝ) ^ m / (m ! : ℝ) := by
        simpa using (Nat.choose_le_pow_div (α := ℝ) m n)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hup; linarith

private lemma factorial_two_mul_eq_local (k : ℕ) : (2 * k)! = (2 ^ k * k !) * (2 * k - 1)‼ := by
  cases k with
  | zero => simp
  | succ k =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_eq_mul_doubleFactorial,
      ← show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.doubleFactorial_two_mul,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

/-- Multinomial fiber count: the number of labelings `lbl : Fin k → Fin 7` whose fibers have
sizes `r t` (`∑ t, r t = k`) satisfies
$\#\{lbl \mid \forall t,\ \#\{i \mid lbl(i) = t\} = r(t)\} \cdot \prod_{t=0}^6 r(t)! = k!$. -/
private lemma card_fin_fun_fiber_eq (k : ℕ) (r : Fin 7 → ℕ) (hr : ∑ t : Fin 7, r t = k) :
    (((Finset.univ : Finset (Fin k → Fin 7)).filter fun lbl ↦
        ∀ t : Fin 7, #{i : Fin k | lbl i = t} = r t).card) * (∏ t : Fin 7, (r t)!) = k ! := by
  classical
  let L := {lbl : Fin k → Fin 7 // ∀ t : Fin 7, #{i : Fin k | lbl i = t} = r t}
  let proj {t : Fin 7} (p : Σ t' : Fin 7, Fin (r t')) (hp : p.1 = t) : Fin (r t) := hp ▸ p.2
  have proj_eq {t : Fin 7} {p : Σ t' : Fin 7, Fin (r t')} {x : Fin (r t)}
      (heq : p = ⟨t, x⟩) (hp : p.1 = t) : proj p hp = x := by
    subst heq; rfl
  have mk_proj {t : Fin 7} (p : Σ t' : Fin 7, Fin (r t')) (hp : p.1 = t) :
      (⟨t, proj p hp⟩ : Σ t' : Fin 7, Fin (r t')) = p := by
    rcases p with ⟨t', x'⟩
    dsimp only at hp
    subst hp
    rfl
  let fb (b : (Σ t : Fin 7, Fin (r t)) ≃ Fin k) (t : Fin 7) :
      Fin (r t) ≃ {i : Fin k // (b.symm i).1 = t} :=
    { toFun := fun x ↦ ⟨b ⟨t, x⟩, by simp⟩
      invFun := fun i ↦ proj (b.symm i.1) i.2
      left_inv := fun x ↦ proj_eq (b.symm_apply_apply ⟨t, x⟩) _
      right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (by
        dsimp only
        rw [mk_proj (b.symm i) hi, b.apply_symm_apply]) }
  have sigma_eq {a₁ a₂ : L} {f₁ : ∀ t, Fin (r t) ≃ {i : Fin k // a₁.1 i = t}}
      {f₂ : ∀ t, Fin (r t) ≃ {i : Fin k // a₂.1 i = t}} (ha : a₁ = a₂)
      (hf : ∀ t x, (f₁ t x).1 = (f₂ t x).1) :
      (⟨a₁, f₁⟩ : Σ lbl : L, ∀ t : Fin 7, Fin (r t) ≃ {i : Fin k // lbl.1 i = t}) =
        ⟨a₂, f₂⟩ := by
    subst ha
    congr 1; funext t; exact Equiv.ext fun x ↦ Subtype.ext (hf t x)
  let e : (Σ lbl : L, ∀ t : Fin 7, Fin (r t) ≃ {i : Fin k // lbl.1 i = t}) ≃
      ((Σ t : Fin 7, Fin (r t)) ≃ Fin k) :=
    { toFun := fun ⟨lbl, f⟩ ↦ (Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv lbl.1)
      invFun := fun b ↦
        ⟨⟨fun i ↦ (b.symm i).1, fun t ↦ by
            rw [← Fintype.card_subtype]
            exact (Fintype.card_congr (fb b t)).symm.trans (Fintype.card_fin (r t))⟩,
         fb b⟩
      left_inv := fun ⟨lbl, f⟩ ↦ by
        let g := (Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv lbl.1)
        have hlbl : (fun i ↦ (g.symm i).1) = lbl.1 := by
          funext i
          obtain ⟨⟨t, x⟩, rfl⟩ := g.surjective i
          rw [g.symm_apply_apply]
          exact ((f t x).2).symm
        exact sigma_eq (Subtype.ext hlbl) fun t x ↦ rfl
      right_inv := fun b ↦ by
        ext ⟨t, x⟩
        simp only [fb, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
          Equiv.sigmaFiberEquiv_apply] }
  have hcardL : Fintype.card L =
      ((Finset.univ : Finset (Fin k → Fin 7)).filter fun lbl ↦
        ∀ t : Fin 7, #{i : Fin k | lbl i = t} = r t).card := by
    rw [Fintype.card_subtype]
  have hcardFib : ∀ lbl : L,
      Fintype.card (∀ t : Fin 7, Fin (r t) ≃ {i : Fin k // lbl.1 i = t}) =
        ∏ t : Fin 7, (r t)! := by
    intro lbl
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hct : Fintype.card {i : Fin k // lbl.1 i = t} = r t := by
      rw [Fintype.card_subtype]
      exact lbl.2 t
    have heq : (Fin (r t) ≃ {i : Fin k // lbl.1 i = t}) ≃ Equiv.Perm (Fin (r t)) :=
      Equiv.equivCongr (Equiv.refl _) (Fintype.equivFinOfCardEq hct)
    rw [Fintype.card_congr heq, Fintype.card_perm, Fintype.card_fin]
  have hdom : Fintype.card (Σ t : Fin 7, Fin (r t)) = k := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    exact hr
  have hcod : Fintype.card ((Σ t : Fin 7, Fin (r t)) ≃ Fin k) = k ! := by
    have heq : ((Σ t : Fin 7, Fin (r t)) ≃ Fin k) ≃ Equiv.Perm (Fin k) :=
      Equiv.equivCongr (Fintype.equivFinOfCardEq hdom) (Equiv.refl _)
    rw [Fintype.card_congr heq, Fintype.card_perm, Fintype.card_fin]
  have htot := Fintype.card_congr e
  rw [Fintype.card_sigma, hcod] at htot
  simp_rw [hcardFib] at htot
  rw [Finset.sum_const, Finset.card_univ, hcardL, smul_eq_mul] at htot
  exact htot

/-- Factorial-moment expectation for a multiplicity vector `r : Fin 7 → ℕ`:
$\mathrm{typeVectorIntersectionSum}(r, n) =
\mathbb{E}_n\left[\prod_{t=0}^6 \binom{X_{t+1, n}}{r(t)}\right]$. -/
noncomputable def typeVectorIntersectionSum (r : Fin 7 → ℕ) (n : ℕ) : ℝ :=
  (∑ op : Fin n → Fin n → Fin n,
      ∏ t : Fin 7, ((countProperType n op t).choose (r t) : ℝ)) /
    ((n ^ (n ^ 2) : ℕ) : ℝ)

/-- Unfolding identity for `typeVectorIntersectionSum`. -/
theorem typeVectorIntersectionSum_def (r : Fin 7 → ℕ) (n : ℕ) :
    typeVectorIntersectionSum r n =
      (∑ op : Fin n → Fin n → Fin n,
          ∏ t : Fin 7, ((countProperType n op t).choose (r t) : ℝ)) /
        ((n ^ (n ^ 2) : ℕ) : ℝ) :=
  rfl

/-- Decomposition of `typeVectorIntersectionSum r n` into the sum over all `k`-configurations
(`k = ∑ t, r t`) whose edge labels have histogram `r`. -/
theorem typeVectorIntersectionSum_eq_sum_config (r : Fin 7 → ℕ) (n : ℕ) :
    typeVectorIntersectionSum r n =
      ∑ C : {C : Config (∑ t : Fin 7, r t) n //
          ∀ t : Fin 7, #{D : C.edges | C.label D = t} = r t},
        (uniformGroupoidMeasure n).real {op | C.1.Realizes op} := by
  classical
  let k := ∑ t : Fin 7, r t
  let P2 : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  let GoodTuple (op : Fin n → Fin n → Fin n) :=
    {S : Fin 7 → Finset (Finset (Fin n)) //
      ∀ t : Fin 7, S t ⊆ P2.filter (fun D ↦ HasProperType op D t) ∧ (S t).card = r t}
  have hop_card : ∀ op : Fin n → Fin n → Fin n,
      (∏ t : Fin 7, ((countProperType n op t).choose (r t) : ℝ)) =
        (Fintype.card (GoodTuple op) : ℝ) := by
    intro op
    have hprod : ∏ t : Fin 7, (countProperType n op t).choose (r t) =
        Fintype.card (GoodTuple op) := by
      let eT : GoodTuple op ≃
          ∀ t : Fin 7, ↥((P2.filter (fun D ↦ HasProperType op D t)).powersetCard (r t)) :=
        { toFun := fun S t ↦ ⟨S.1 t, Finset.mem_powersetCard.mpr (S.2 t)⟩
          invFun := fun f ↦ ⟨fun t ↦ (f t).1, fun t ↦ Finset.mem_powersetCard.mp (f t).2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr eT, Fintype.card_pi]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [Fintype.card_coe, Finset.card_powersetCard, countProperType_eq_card_filter]
    exact_mod_cast hprod
  let GoodCfg := {C : Config k n // ∀ t : Fin 7, #{D : C.edges | C.label D = t} = r t}
  let ePair : (Σ op : Fin n → Fin n → Fin n, GoodTuple op) ≃
      (Σ C : GoodCfg, {op : Fin n → Fin n → Fin n // C.1.Realizes op}) :=
    { toFun := fun ⟨op, S⟩ ↦
        have hdisj : Pairwise (Function.onFun Disjoint S.1) := fun t₁ t₂ hne ↦
          Finset.disjoint_left.mpr fun D hD₁ hD₂ ↦ hne (Fin.succ_inj.mp (hasTwoSetType_unique
            (Finset.mem_filter.mp ((S.2 t₁).1 hD₁)).2
            (Finset.mem_filter.mp ((S.2 t₂).1 hD₂)).2))
        have hunion_card : (Finset.univ.biUnion S.1).card = k := by
          rw [Finset.card_biUnion (fun t₁ _ t₂ _ hne ↦ hdisj hne)]
          exact Finset.sum_congr rfl fun t _ ↦ (S.2 t).2
        have hunion_sub : ∀ D ∈ Finset.univ.biUnion S.1, D.card = 2 := fun D hD ↦ by
          obtain ⟨t, _, hDt⟩ := Finset.mem_biUnion.mp hD
          exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ((S.2 t).1 hDt)).1).2
        have hlbl : ∀ D : ↥(Finset.univ.biUnion S.1),
            ∃ t : Fin 7, D.1 ∈ S.1 t := fun D ↦ by
          obtain ⟨t, _, hDt⟩ := Finset.mem_biUnion.mp D.2
          exact ⟨t, hDt⟩
        have hreal : ∀ D (hD : D ∈ Finset.univ.biUnion S.1),
            HasProperType op D ((hlbl ⟨D, hD⟩).choose) := fun D hD ↦
          (Finset.mem_filter.mp ((S.2 _).1 (hlbl ⟨D, hD⟩).choose_spec)).2
        have hhist : ∀ t : Fin 7,
            #{D : ↥(Finset.univ.biUnion S.1) | (hlbl D).choose = t} = r t := fun t ↦ by
          have heq : (Finset.univ.filter fun D : ↥(Finset.univ.biUnion S.1) ↦
              (hlbl D).choose = t).image Subtype.val = S.1 t := by
            ext D
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Subtype.exists]
            constructor
            · rintro ⟨D, hD, hch, rfl⟩
              rw [← hch]
              exact (hlbl ⟨D, hD⟩).choose_spec
            · intro hDt
              have hD : D ∈ Finset.univ.biUnion S.1 :=
                Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hDt⟩
              refine ⟨D, hD, ?_, rfl⟩
              have h1 := (hlbl ⟨D, hD⟩).choose_spec
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj hne) h1 hDt
          rw [← (S.2 t).2, ← heq, Finset.card_image_of_injective _ Subtype.val_injective]
        ⟨⟨⟨Finset.univ.biUnion S.1, hunion_card, hunion_sub,
            fun D ↦ (hlbl D).choose, ⟨op, hreal⟩⟩, hhist⟩, ⟨op, hreal⟩⟩
      invFun := fun ⟨C, op⟩ ↦
        ⟨op.1, ⟨fun t ↦ (Finset.univ.filter fun D : C.1.edges ↦ C.1.label D = t).image Subtype.val,
          fun t ↦ ⟨fun D hD ↦ by
            obtain ⟨D', hD', rfl⟩ := Finset.mem_image.mp hD
            rw [Finset.mem_filter] at hD' ⊢
            refine ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, C.1.edge_card_two D'.1 D'.2⟩, ?_⟩
            rw [← hD'.2]
            exact op.2 D'.1 D'.2,
            by rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact C.2 t⟩⟩⟩
      left_inv := fun ⟨op, S⟩ ↦ by
        have hdisj : Pairwise (Function.onFun Disjoint S.1) := fun t₁ t₂ hne ↦
          Finset.disjoint_left.mpr fun D hD₁ hD₂ ↦ hne (Fin.succ_inj.mp (hasTwoSetType_unique
            (Finset.mem_filter.mp ((S.2 t₁).1 hD₁)).2
            (Finset.mem_filter.mp ((S.2 t₂).1 hD₂)).2))
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun t ↦ ?_)))
        ext D
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
        constructor
        · rintro ⟨D, hD, hch, rfl⟩
          rw [← hch]
          exact Classical.choose_spec (p := fun t' ↦ D ∈ S.1 t') _
        · intro hDt
          have hD : D ∈ Finset.univ.biUnion S.1 :=
            Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hDt⟩
          refine ⟨D, hD, ?_, rfl⟩
          have h1 := Classical.choose_spec (p := fun t' ↦ D ∈ S.1 t') ⟨t, hDt⟩
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) h1 hDt
      right_inv := fun ⟨C, op⟩ ↦ by
        have pair_eq {c₁ c₂ : GoodCfg}
            {o₁ : {op : Fin n → Fin n → Fin n // c₁.1.Realizes op}}
            {o₂ : {op : Fin n → Fin n → Fin n // c₂.1.Realizes op}}
            (hc : c₁ = c₂) (ho : o₁.1 = o₂.1) :
            (⟨c₁, o₁⟩ : Σ C : GoodCfg, {op : Fin n → Fin n → Fin n // C.1.Realizes op}) =
              ⟨c₂, o₂⟩ := by
          subst hc; exact congrArg (Sigma.mk c₁) (Subtype.ext ho)
        have heqEdges : Finset.univ.biUnion
            (fun t : Fin 7 ↦ (Finset.univ.filter fun D : C.1.edges ↦ C.1.label D = t).image
              Subtype.val) = C.1.edges := by
          ext D
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_filter, Subtype.exists]
          exact ⟨fun ⟨_, _, hD, _, rfl⟩ ↦ hD, fun hD ↦ ⟨C.1.label ⟨D, hD⟩, D, hD, rfl, rfl⟩⟩
        refine pair_eq ?_ rfl
        apply Subtype.ext
        refine Config.ext heqEdges fun D h₁ h₂ ↦ ?_
        dsimp only
        have h1 := Classical.choose_spec (p := fun t' ↦
          D ∈ (Finset.univ.filter fun D' : C.1.edges ↦ C.1.label D' = t').image Subtype.val)
          ⟨C.1.label ⟨D, h₂⟩, Finset.mem_image.mpr
            ⟨⟨D, h₂⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
        obtain ⟨D', hD', hEq⟩ := Finset.mem_image.mp h1
        have hDD' : D' = ⟨D, h₂⟩ := Subtype.ext hEq
        subst hDD'
        exact (Finset.mem_filter.mp hD').2.symm }
  have hsum_eq : (∑ op : Fin n → Fin n → Fin n,
        ∏ t : Fin 7, ((countProperType n op t).choose (r t) : ℝ)) =
      ∑ C : GoodCfg,
        ((Finset.univ.filter (· ∈ {op : Fin n → Fin n → Fin n | C.1.Realizes op})).card : ℝ) := by
    simp_rw [hop_card]
    have h1 : (∑ op : Fin n → Fin n → Fin n, (Fintype.card (GoodTuple op) : ℝ)) =
        (Fintype.card (Σ op : Fin n → Fin n → Fin n, GoodTuple op) : ℝ) := by
      rw [Fintype.card_sigma, Nat.cast_sum]
    have h2 : (∑ C : GoodCfg,
          ((Finset.univ.filter (· ∈ {op : Fin n → Fin n → Fin n | C.1.Realizes op})).card : ℝ)) =
        (Fintype.card (Σ C : GoodCfg, {op : Fin n → Fin n → Fin n // C.1.Realizes op}) : ℝ) := by
      rw [Fintype.card_sigma, Nat.cast_sum]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      rw [Fintype.card_subtype]
      rfl
    rw [h1, h2, Fintype.card_congr ePair]
  rw [typeVectorIntersectionSum_def, hsum_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [uniformGroupoidMeasure_real_apply]

private lemma unlblDisj_realizable {n : ℕ} {E : Finset (Finset (Fin n))}
    (hcard2 : ∀ D ∈ E, D.card = 2)
    (hdisj : ∀ D₁ ∈ E, ∀ D₂ ∈ E, D₁ ≠ D₂ → Disjoint D₁ D₂)
    (lbl : E → Fin 7) :
    ∃ op : Fin n → Fin n → Fin n, ∀ D (hD : D ∈ E), HasProperType op D (lbl ⟨D, hD⟩) := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | ⟨D₀, hD₀⟩
  · exact ⟨fun x _ ↦ x, fun D hD ↦ False.elim (Finset.notMem_empty D hD)⟩
  · have hn2 : 2 ≤ n := by
      have hle := Finset.card_le_univ D₀
      rw [hcard2 D₀ hD₀, Fintype.card_fin] at hle
      exact hle
    let x₀ : Fin n := ⟨0, by omega⟩
    let y₀ : Fin n := ⟨1, by omega⟩
    have hxy₀ : x₀ ≠ y₀ := fun h ↦ by have := congrArg Fin.val h; simp [x₀, y₀] at this
    let minOf (D : E) : Fin n :=
      D.1.min' (Finset.card_pos.mp (by rw [hcard2 D.1 D.2]; omega))
    let patChoice (t : Fin 7) (a b : Fin 2) : Fin n :=
      if properTypePattern t a b = 0 then x₀ else y₀
    let idx (D : E) (p : Fin n) : Fin 2 := if p = minOf D then 0 else 1
    let op (p q : Fin n) : Fin n :=
      if hpq : ∃ D : E, p ∈ D.1 ∧ q ∈ D.1 then
        patChoice (lbl hpq.choose) (idx hpq.choose p) (idx hpq.choose q)
      else x₀
    have hop_eq : ∀ (D : E) {p q : Fin n}, p ∈ D.1 → q ∈ D.1 →
        op p q = patChoice (lbl D) (idx D p) (idx D q) := by
      intro D p q hp hq
      dsimp only [op]
      split_ifs with hpq
      · have hDEq : hpq.choose = D := by
          by_contra hne
          have hne' : hpq.choose.1 ≠ D.1 := fun h ↦ hne (Subtype.ext h)
          exact Finset.disjoint_left.mp
            (hdisj hpq.choose.1 hpq.choose.2 D.1 D.2 hne') hpq.choose_spec.1 hp
        rw [hDEq]
      · exact False.elim (hpq ⟨D, hp, hq⟩)
    refine ⟨op, fun D hD ↦ ?_⟩
    obtain ⟨a, b, hab_ne, hDab⟩ := Finset.card_eq_two.mp (hcard2 D hD)
    let u := min a b
    let v := max a b
    have huv : u < v := by
      rcases lt_or_gt_of_ne hab_ne with h | h
      · simpa [u, v, min_eq_left h.le, max_eq_right h.le] using h
      · simpa [u, v, min_eq_right h.le, max_eq_left h.le] using h
    have hDuv : D = {u, v} := by
      rcases lt_or_gt_of_ne hab_ne with h | h
      · simp [u, v, min_eq_left h.le, max_eq_right h.le, hDab]
      · simp [u, v, min_eq_right h.le, max_eq_left h.le, hDab, Finset.pair_comm]
    have hmin : minOf ⟨D, hD⟩ = u :=
      le_antisymm (Finset.min'_le D u (by simp [hDuv]))
        (Finset.le_min' D _ _ fun z hz ↦ by
          simp only [hDuv, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> [exact le_rfl; exact huv.le])
    have hu_idx : idx ⟨D, hD⟩ u = 0 := by simp [idx, hmin]
    have hv_idx : idx ⟨D, hD⟩ v = 1 := by simp [idx, hmin, huv.ne.symm]
    have hu_mem : u ∈ D := by simp [hDuv]
    have hv_mem : v ∈ D := by simp [hDuv]
    rw [hasProperType_iff]
    exact ⟨u, v, huv, hDuv, x₀, y₀, fun _ ↦ hxy₀,
      (hop_eq ⟨D, hD⟩ hu_mem hu_mem).trans
        (by simp only [patChoice, hu_idx, properTypePattern_def]; exact if_congr Iff.rfl rfl rfl),
      (hop_eq ⟨D, hD⟩ hu_mem hv_mem).trans
        (by
          simp only [patChoice, hu_idx, hv_idx, properTypePattern_def]
          exact if_congr Iff.rfl rfl rfl),
      (hop_eq ⟨D, hD⟩ hv_mem hu_mem).trans
        (by
          simp only [patChoice, hv_idx, hu_idx, properTypePattern_def]
          exact if_congr Iff.rfl rfl rfl),
      (hop_eq ⟨D, hD⟩ hv_mem hv_mem).trans
        (by simp only [patChoice, hv_idx, properTypePattern_def]; exact if_congr Iff.rfl rfl rfl)⟩

/-- Convergence of `typeVectorIntersectionSum r n` to
$\prod_{t=0}^6 \frac{(1/2)^{r(t)}}{r(t)!}$ for every multiplicity vector `r : Fin 7 → ℕ`. -/
theorem tendsto_typeVectorIntersectionSum_eq (r : Fin 7 → ℕ) :
    Tendsto (fun n : ℕ ↦ typeVectorIntersectionSum r n) atTop
      (𝓝 (∏ t : Fin 7, ((1 / 2 : ℝ) ^ (r t) / ((r t)! : ℝ)))) := by
  classical
  let k := ∑ t : Fin 7, r t
  have hnonDisj : Tendsto (fun n : ℕ ↦
      ∑ C : {C : Config k n //
          ¬ C.IsDisjoint ∧ ∀ t : Fin 7, #{D : C.edges | C.label D = t} = r t},
        (uniformGroupoidMeasure n).real {op | C.1.Realizes op}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ ?_) (tendsto_nonDisjointSum_zero k)
    rw [nonDisjointSum_def]
    let emb : {C : Config k n //
          ¬ C.IsDisjoint ∧ ∀ t : Fin 7, #{D : C.edges | C.label D = t} = r t} ↪
        {C : Config k n // ¬ C.IsDisjoint} :=
      ⟨fun C ↦ ⟨C.1, C.2.1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hmap :
        (∑ C : {C : Config k n //
            ¬ C.IsDisjoint ∧ ∀ t : Fin 7, #{D : C.edges | C.label D = t} = r t},
          (uniformGroupoidMeasure n).real {op | C.1.Realizes op}) =
        ∑ x ∈ (Finset.univ : Finset {C : Config k n //
            ¬ C.IsDisjoint ∧ ∀ t : Fin 7, #{D : C.edges | C.label D = t} = r t}).map emb,
          (uniformGroupoidMeasure n).real {op | x.1.Realizes op} := by
      rw [Finset.sum_map]
      rfl
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ ↦ measureReal_nonneg)
  let DisjVec (n : ℕ) :=
    {C : Config k n // C.IsDisjoint ∧ ∀ t : Fin 7, #{D : C.edges | C.label D = t} = r t}
  let LblFib := {lbl : Fin k → Fin 7 // ∀ t : Fin 7, #{i : Fin k | lbl i = t} = r t}
  have hdisj : Tendsto (fun n : ℕ ↦
      ∑ C : DisjVec n, (uniformGroupoidMeasure n).real {op | C.1.Realizes op}) atTop
      (𝓝 (∏ t : Fin 7, ((1 / 2 : ℝ) ^ (r t) / ((r t)! : ℝ)))) := by
    have hterm : Tendsto (fun n : ℕ ↦
        ((Fintype.card LblFib * (2 * k - 1)‼ : ℕ) : ℝ) *
          ((n.choose (2 * k) : ℝ) / (n : ℝ) ^ (2 * k)) *
          (1 - 1 / (n : ℝ)) ^ k) atTop
        (𝓝 (∏ t : Fin 7, ((1 / 2 : ℝ) ^ (r t) / ((r t)! : ℝ)))) := by
      have hsub : Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) ^ k) atTop (𝓝 ((1 - 0 : ℝ) ^ k)) :=
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).pow k
      rw [sub_zero, one_pow] at hsub
      have hprod := (tendsto_const_nhds (x := ((Fintype.card LblFib * (2 * k - 1)‼ : ℕ) : ℝ))).mul
        (tendsto_choose_div_pow_local (2 * k)) |>.mul hsub
      have hfib_nat : Fintype.card LblFib * (∏ t : Fin 7, (r t)!) = k ! := by
        rw [Fintype.card_subtype]
        exact card_fin_fun_fiber_eq k r rfl
      have hlim : ((Fintype.card LblFib * (2 * k - 1)‼ : ℕ) : ℝ) *
            (1 / ((2 * k)! : ℝ)) * 1 =
          ∏ t : Fin 7, ((1 / 2 : ℝ) ^ (r t) / ((r t)! : ℝ)) := by
        rw [mul_one, factorial_two_mul_eq_local k, Finset.prod_div_distrib,
          Finset.prod_pow_eq_pow_sum]
        have hdf : ((2 * k - 1)‼ : ℝ) ≠ 0 := by positivity
        have hkfac : (k ! : ℝ) ≠ 0 := by positivity
        have hfib_real : (Fintype.card LblFib : ℝ) * (∏ t : Fin 7, ((r t)! : ℝ)) = (k ! : ℝ) := by
          exact_mod_cast hfib_nat
        have hprod_ne : (∏ t : Fin 7, ((r t)! : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun t _ ↦ by positivity
        have hsumr : (∑ t : Fin 7, r t) = k := rfl
        rw [hsumr, div_pow, one_pow]
        push_cast
        field_simp [hdf, hkfac, hprod_ne]
        rw [← hfib_real]
      rwa [hlim] at hprod
    refine hterm.congr' (eventually_atTop.mpr ⟨max 1 (2 * k), fun n hn ↦ ?_⟩)
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hnk : 2 * k ≤ n := le_trans (le_max_right _ _) hn
    have hn0 : (0 : ℝ) < n := by positivity
    dsimp only
    have htermC : ∀ C : DisjVec n,
        (uniformGroupoidMeasure n).real {op | C.1.Realizes op} =
          ((n : ℝ) * ((n : ℝ) - 1)) ^ k / (n : ℝ) ^ (4 * k) := fun C ↦ by
      rw [uniformGroupoidMeasure_real_apply]
      have hfilt : (Finset.univ.filter (· ∈ {op : Fin n → Fin n → Fin n | C.1.Realizes op})).card =
          #{op : Fin n → Fin n → Fin n | C.1.Realizes op} := rfl
      have h4k : 4 * k ≤ n ^ 2 := by
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · rw [hk0]; simp
        · nlinarith
      have hpow : ((n ^ (n ^ 2) : ℕ) : ℝ) = (n : ℝ) ^ (4 * k) * (n : ℝ) ^ (n ^ 2 - 4 * k) := by
        rw [Nat.cast_pow, ← pow_add, Nat.add_sub_of_le h4k]
      rw [hfilt, card_realizes_disjoint C.2.1, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul,
        Nat.cast_sub hn1, Nat.cast_one, Nat.cast_pow, hpow]
      exact mul_div_mul_right _ _ (by positivity)
    let UnlblDisj :=
      {E : Finset (Finset (Fin n)) // E.card = k ∧ (∀ D ∈ E, D.card = 2) ∧
        ∀ D₁ ∈ E, ∀ D₂ ∈ E, D₁ ≠ D₂ → Disjoint D₁ D₂}
    have hcard_unlbl : Fintype.card UnlblDisj = (2 * k - 1)‼ * n.choose (2 * k) := by
      let eAll : {C : Config k n // C.IsDisjoint} ≃ Σ E : UnlblDisj, (E.1 → Fin 7) :=
        { toFun := fun C ↦ ⟨⟨C.1.edges, C.1.card_edges, C.1.edge_card_two, C.2⟩, C.1.label⟩
          invFun := fun ⟨E, lbl⟩ ↦
            ⟨⟨E.1, E.2.1, E.2.2.1, lbl, unlblDisj_realizable E.2.2.1 E.2.2.2 lbl⟩, E.2.2.2⟩
          left_inv := fun ⟨C, _⟩ ↦ Subtype.ext (Config.ext rfl fun _ _ _ ↦ rfl)
          right_inv := fun ⟨⟨_, _, _, _⟩, _⟩ ↦ rfl }
      have h1 : Fintype.card {C : Config k n // C.IsDisjoint} =
          Fintype.card UnlblDisj * 7 ^ k := by
        rw [Fintype.card_congr eAll, Fintype.card_sigma]
        have hfib7 : ∀ E : UnlblDisj, Fintype.card (E.1 → Fin 7) = 7 ^ k := fun E ↦ by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, E.2.1]
        simp_rw [hfib7]
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have h2 : Fintype.card {C : Config k n // C.IsDisjoint} =
          ((2 * k - 1)‼ * n.choose (2 * k)) * 7 ^ k := by
        rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (disjointConfigSetoid k n))),
          Fintype.card_sigma]
        simp_rw [card_disjointConfigClass_eq_choose]
        rw [Finset.sum_const, Finset.card_univ, card_disjointConfigQuotient_eq_of_le hnk,
          smul_eq_mul]
        ring
      exact Nat.mul_right_cancel (by positivity : 0 < 7 ^ k) (h1.symm.trans h2)
    have hcard_vec : Fintype.card (DisjVec n) =
        Fintype.card LblFib * (2 * k - 1)‼ * n.choose (2 * k) := by
      let eVec : DisjVec n ≃
          Σ E : UnlblDisj, {lbl : E.1 → Fin 7 // ∀ t : Fin 7, #{D : E.1 | lbl D = t} = r t} :=
        { toFun := fun C ↦
            ⟨⟨C.1.edges, C.1.card_edges, C.1.edge_card_two, C.2.1⟩, ⟨C.1.label, C.2.2⟩⟩
          invFun := fun ⟨E, lbl⟩ ↦
            ⟨⟨E.1, E.2.1, E.2.2.1, lbl.1, unlblDisj_realizable E.2.2.1 E.2.2.2 lbl.1⟩,
              E.2.2.2, lbl.2⟩
          left_inv := fun ⟨C, _, _⟩ ↦ Subtype.ext (Config.ext rfl fun _ _ _ ↦ rfl)
          right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ ↦ rfl }
      have hfibL : ∀ E : UnlblDisj,
          Fintype.card {lbl : E.1 → Fin 7 // ∀ t : Fin 7, #{D : E.1 | lbl D = t} = r t} =
            Fintype.card LblFib := fun E ↦ by
        let eFin : Fin k ≃ E.1 :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe E.1 |>.trans E.2.1)).symm
        refine Fintype.card_congr
          { toFun := fun ⟨lbl, h⟩ ↦ ⟨fun i ↦ lbl (eFin i), fun t ↦ by
              have heq := Fintype.card_congr
                (Equiv.subtypeEquiv eFin (p := fun i ↦ lbl (eFin i) = t)
                  (q := fun D ↦ lbl D = t) fun _ ↦ Iff.rfl)
              rw [← Fintype.card_subtype]
              exact heq.trans ((Fintype.card_subtype _).trans (h t))⟩
            invFun := fun ⟨lbl, h⟩ ↦ ⟨fun D ↦ lbl (eFin.symm D), fun t ↦ by
              have heq := Fintype.card_congr
                (Equiv.subtypeEquiv eFin.symm (p := fun D ↦ lbl (eFin.symm D) = t)
                  (q := fun i ↦ lbl i = t) fun _ ↦ Iff.rfl)
              rw [← Fintype.card_subtype]
              exact heq.trans ((Fintype.card_subtype _).trans (h t))⟩
            left_inv := fun ⟨lbl, _⟩ ↦
              Subtype.ext (funext fun D ↦ congrArg lbl (eFin.apply_symm_apply D))
            right_inv := fun ⟨lbl, _⟩ ↦
              Subtype.ext (funext fun i ↦ congrArg lbl (eFin.symm_apply_apply i)) }
      rw [Fintype.card_congr eVec, Fintype.card_sigma]
      simp_rw [hfibL]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_unlbl]
      ring
    rw [Finset.sum_congr rfl fun C _ ↦ htermC C, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hcard_vec, show 4 * k = 2 * k + 2 * k by ring, pow_add]
    have hsq : ((n : ℝ) * ((n : ℝ) - 1)) ^ k = (n : ℝ) ^ (2 * k) * (1 - 1 / (n : ℝ)) ^ k := by
      calc ((n : ℝ) * ((n : ℝ) - 1)) ^ k
          = ((n : ℝ) ^ 2 * (1 - 1 / (n : ℝ))) ^ k := by congr 1; field_simp [hn0.ne']
        _ = (n : ℝ) ^ (2 * k) * (1 - 1 / (n : ℝ)) ^ k := by rw [mul_pow, ← pow_mul, mul_comm 2 k]
    rw [hsq, mul_div_mul_left _ _ (by positivity : (n : ℝ) ^ (2 * k) ≠ 0)]
    push_cast
    ring
  have hsplit_all : ∀ n : ℕ, typeVectorIntersectionSum r n =
      (∑ C : {C : Config k n //
          ¬ C.IsDisjoint ∧ ∀ t : Fin 7, #{D : C.edges | C.label D = t} = r t},
        (uniformGroupoidMeasure n).real {op | C.1.Realizes op}) +
      (∑ C : DisjVec n, (uniformGroupoidMeasure n).real {op | C.1.Realizes op}) := by
    intro n
    rw [typeVectorIntersectionSum_eq_sum_config]
    let eS : {C : Config k n // ∀ t : Fin 7, #{D : C.edges | C.label D = t} = r t} ≃
        {C : Config k n // ¬ C.IsDisjoint ∧ ∀ t : Fin 7, #{D : C.edges | C.label D = t} = r t} ⊕
        DisjVec n :=
      { toFun := fun C ↦ if h : C.1.IsDisjoint then Sum.inr ⟨C.1, h, C.2⟩ else Sum.inl ⟨C.1, h, C.2⟩
        invFun := Sum.elim (fun C ↦ ⟨C.1, C.2.2⟩) (fun C ↦ ⟨C.1, C.2.2⟩)
        left_inv := fun ⟨C, h2⟩ ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun s ↦ by
          rcases s with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
          · dsimp only; split_ifs with h <;> [exact False.elim (h1 h); rfl]
          · dsimp only; split_ifs with h <;> [rfl; exact False.elim (h h1)] }
    rw [Fintype.sum_equiv eS _ (Sum.elim
          (fun C : {C : Config k n // ¬ C.IsDisjoint ∧
              ∀ t : Fin 7, #{D : C.edges | C.label D = t} = r t} ↦
            (uniformGroupoidMeasure n).real {op | C.1.Realizes op})
          (fun C : DisjVec n ↦
            (uniformGroupoidMeasure n).real {op | C.1.Realizes op}))
        (fun C ↦ by simp only [eS, Equiv.coe_fn_mk]; split_ifs <;> rfl), Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
  simp_rw [hsplit_all]
  simpa using hnonDisj.add hdisj

private lemma mem_piFinset_range_succ_of_sum_le {r M : ℕ} {f : Fin r → ℕ}
    (hf : ∑ i : Fin r, f i ≤ M) :
    f ∈ Fintype.piFinset fun _ : Fin r ↦ Finset.range (M + 1) := by
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hf

private lemma sum_piFinset_filter_sum_eq_zero {R : Type*} [CommSemiring R] (s : ℕ)
    (g : Fin 0 → ℕ → R) :
    (∑ f ∈ (Fintype.piFinset fun _ : Fin 0 ↦ Finset.range (s + 1)).filter
        (fun f ↦ ∑ i : Fin 0, f i = s),
      ∏ i : Fin 0, g i (f i)) =
    if s = 0 then 1 else 0 := by
  cases s with
  | zero =>
    have huniv : ((Fintype.piFinset fun _ : Fin 0 ↦ Finset.range 1).filter
        (fun f ↦ ∑ i : Fin 0, f i = 0)) = {0} := by
      ext f
      rw [Finset.mem_filter, Finset.mem_singleton, Fintype.mem_piFinset]
      exact ⟨fun _ ↦ Subsingleton.elim f 0, fun _ ↦ ⟨fun i ↦ i.elim0, Finset.sum_empty⟩⟩
    rw [huniv, Finset.sum_singleton]
    simp
  | succ s =>
    have hemp : ((Fintype.piFinset fun _ : Fin 0 ↦ Finset.range (s + 2)).filter
        (fun f ↦ ∑ i : Fin 0, f i = s + 1)) = ∅ := by
      ext f
      simp
    rw [hemp, Finset.sum_empty]
    simp

private lemma sum_piFinset_filter_sum_eq_succ {R : Type*} [CommSemiring R] (r m : ℕ)
    (g : Fin (r + 1) → ℕ → R) :
    (∑ f ∈ (Fintype.piFinset fun _ : Fin (r + 1) ↦ Finset.range (m + 1)).filter
        (fun f ↦ ∑ i : Fin (r + 1), f i = m),
      ∏ i : Fin (r + 1), g i (f i)) =
    ∑ a ∈ Finset.range (m + 1), g 0 a *
      (∑ f' ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.range (m - a + 1)).filter
          (fun f' ↦ ∑ i : Fin r, f' i = m - a),
        ∏ i : Fin r, g i.succ (f' i)) := by
  let S (a : ℕ) : Finset (Fin (r + 1) → ℕ) :=
    ((Fintype.piFinset fun _ : Fin r ↦ Finset.range (m - a + 1)).filter
      (fun f' ↦ ∑ i : Fin r, f' i = m - a)).map
      ⟨Fin.cons (α := fun _ ↦ ℕ) a, fun g₁ g₂ h ↦ funext fun i ↦ congrFun h i.succ⟩
  have hpart : ((Fintype.piFinset fun _ : Fin (r + 1) ↦ Finset.range (m + 1)).filter
        (fun f ↦ ∑ i : Fin (r + 1), f i = m)) =
      (Finset.range (m + 1)).biUnion S := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, S, Finset.mem_map]
    constructor
    · rintro ⟨_, hf⟩
      have hf' : f 0 + ∑ i : Fin r, f i.succ = m := by rwa [Fin.sum_univ_succ] at hf
      have ha : f 0 < m + 1 := by omega
      have htail : ∑ i : Fin r, f i.succ = m - f 0 := by omega
      refine ⟨f 0, ha, ⟨fun i ↦ f i.succ, ⟨mem_piFinset_range_succ_of_sum_le htail.le, htail⟩, ?_⟩⟩
      change Fin.cons (α := fun _ ↦ ℕ) (f 0) (fun i ↦ f i.succ) = f
      funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    · rintro ⟨a, ha, g', ⟨_, hg'⟩, rfl⟩
      change _ ∈ Fintype.piFinset _ ∧ ∑ i : Fin (r + 1), Fin.cons (α := fun _ ↦ ℕ) a g' i = m
      have hsum : ∑ i : Fin (r + 1), Fin.cons (α := fun _ ↦ ℕ) a g' i = m := by
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        omega
      exact ⟨mem_piFinset_range_succ_of_sum_le hsum.le, hsum⟩
  have hdisj : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint S := by
    intro a₁ _ a₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro f hf₁ hf₂
    obtain ⟨g₁, _, rfl⟩ := Finset.mem_map.mp hf₁
    obtain ⟨g₂, _, hEq⟩ := Finset.mem_map.mp hf₂
    exact hne (congrFun hEq 0).symm
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f' _ ↦ ?_
  change (∏ i : Fin (r + 1), g i (Fin.cons (α := fun _ ↦ ℕ) a f' i)) =
    g 0 a * ∏ i : Fin r, g i.succ (f' i)
  rw [Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]

private lemma sum_piFinset_choose_eq (r : ℕ) (d : Fin r → ℕ) (s : ℕ) :
    (∑ j ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.range (s + 1)).filter
        (fun j ↦ ∑ i : Fin r, j i = s),
      ∏ i : Fin r, (d i).choose (j i)) =
    (∑ i : Fin r, d i).choose s := by
  induction r generalizing s with
  | zero =>
    rw [sum_piFinset_filter_sum_eq_zero]
    cases s <;> simp
  | succ r ih =>
    rw [sum_piFinset_filter_sum_eq_succ]
    have hstep : ∀ a ∈ Finset.range (s + 1),
        (d 0).choose a *
          (∑ f' ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.range (s - a + 1)).filter
              (fun f' ↦ ∑ i : Fin r, f' i = s - a),
            ∏ i : Fin r, (d i.succ).choose (f' i)) =
        (d 0).choose a * (∑ i : Fin r, d i.succ).choose (s - a) := by
      intro a _
      rw [ih (fun i ↦ d i.succ) (s - a)]
    rw [Finset.sum_congr rfl hstep,
      ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (d 0).choose a * (∑ i : Fin r, d i.succ).choose b) s,
      ← Nat.add_choose_eq, ← Fin.sum_univ_succ]

private lemma sum_piFinset_pow_div_factorial (r s : ℕ) (x : ℝ) :
    (∑ f ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.range (s + 1)).filter
        (fun f ↦ ∑ i : Fin r, f i = s),
      ∏ i : Fin r, (x ^ (f i) / ((f i)! : ℝ))) =
    ((r : ℝ) * x) ^ s / (s ! : ℝ) := by
  induction r generalizing s with
  | zero =>
    rw [sum_piFinset_filter_sum_eq_zero s (fun _ k ↦ x ^ k / (k ! : ℝ))]
    cases s <;> simp
  | succ r ih =>
    rw [sum_piFinset_filter_sum_eq_succ r s (fun _ k ↦ x ^ k / (k ! : ℝ))]
    have hstep : ∀ a ∈ Finset.range (s + 1),
        (x ^ a / (a ! : ℝ)) *
          (∑ f' ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.range (s - a + 1)).filter
              (fun f' ↦ ∑ i : Fin r, f' i = s - a),
            ∏ i : Fin r, (x ^ (f' i) / ((f' i)! : ℝ))) =
        (x ^ a * ((r : ℝ) * x) ^ (s - a) * (s.choose a : ℝ)) / (s ! : ℝ) := by
      intro a ha
      rw [ih (s - a)]
      have has : a ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hch : (s.choose a : ℝ) * (a ! : ℝ) * ((s - a)! : ℝ) = (s ! : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial has
      have h1 : (a ! : ℝ) ≠ 0 := by positivity
      have h2 : ((s - a)! : ℝ) ≠ 0 := by positivity
      have h3 : (s ! : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2, h3]
      rw [← hch]
      ring
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_div, ← add_pow x ((r : ℝ) * x) s]
    congr 2
    push_cast
    ring

private lemma neg_pow_choose_mul_pow_div_factorial (a k : ℕ) (x : ℝ) :
    (-1 : ℝ) ^ k * (((a + k).choose a : ℝ) * (x ^ (a + k) / ((a + k)! : ℝ))) =
      (x ^ a / (a ! : ℝ)) * ((-x) ^ k / (k ! : ℝ)) := by
  have hch : ((a + k).choose a : ℝ) * (a ! : ℝ) * (k ! : ℝ) = ((a + k)! : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a k)
    rw [Nat.add_sub_cancel_left] at hnat
    exact_mod_cast hnat
  have h1 : (a ! : ℝ) ≠ 0 := by positivity
  have h2 : (k ! : ℝ) ≠ 0 := by positivity
  have h3 : ((a + k)! : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2, h3]
  rw [← hch, pow_add, neg_pow]
  ring

/-- Vector inclusion-exclusion polynomial for target counts `m : Fin 7 → ℕ` and order `M : ℕ`:
for any observed counts `c : Fin 7 → ℕ`,
- if `M = 2 * K - 1` (odd, `1 ≤ K`), the polynomial is $\le \mathbf{1}_{c = m}$;
- if `M = 2 * K` (even), the polynomial is $\ge \mathbf{1}_{c = m}$. -/
private lemma vectorBonferroni_eval (m c : Fin 7 → ℕ) (M : ℕ) :
    (∑ j ∈ (Fintype.piFinset fun _ : Fin 7 ↦ Finset.range (M + 1)).filter
        (fun j ↦ ∑ t : Fin 7, j t ≤ M),
      ∏ t : Fin 7, ((-1 : ℝ) ^ (j t) *
        (((m t + j t).choose (m t) : ℝ) * ((c t).choose (m t + j t) : ℝ)))) =
      if c = m then 1
      else if ∀ t : Fin 7, m t ≤ c t then
        (∏ t : Fin 7, ((c t).choose (m t) : ℝ)) *
          ((-1 : ℝ) ^ M * (((∑ t : Fin 7, (c t - m t)) - 1).choose M : ℝ))
      else 0 := by
  classical
  let Jset := (Fintype.piFinset fun _ : Fin 7 ↦ Finset.range (M + 1)).filter
    (fun j ↦ ∑ t : Fin 7, j t ≤ M)
  by_cases hle : ∀ t : Fin 7, m t ≤ c t
  · by_cases heq : c = m
    · subst heq
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        have hex : ∃ t : Fin 7, 0 < j t := by
          by_contra hall
          push Not at hall
          apply hj0; funext t; exact Nat.eq_zero_of_le_zero (hall t)
        obtain ⟨t, ht⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
        rw [Nat.choose_eq_zero_of_lt (by omega : c t < c t + j t)]
        simp
      · intro h0
        exfalso; apply h0
        simp [Fintype.mem_piFinset]
    · simp only [heq, ↓reduceIte, hle]
      let d : Fin 7 → ℕ := fun t ↦ c t - m t
      have hd_add : ∀ t : Fin 7, c t = m t + d t := fun t ↦ (Nat.add_sub_of_le (hle t)).symm
      have hd_pos : 1 ≤ ∑ t : Fin 7, d t := by
        by_contra h0
        push Not at h0
        apply heq; funext t
        have hdt : d t = 0 := Nat.eq_zero_of_le_zero ((Finset.single_le_sum
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)).trans (by omega))
        have := hd_add t; omega
      have hterm : ∀ j ∈ Jset,
          (∏ t : Fin 7, ((-1 : ℝ) ^ (j t) *
            (((m t + j t).choose (m t) : ℝ) * ((c t).choose (m t + j t) : ℝ)))) =
          (∏ t : Fin 7, ((c t).choose (m t) : ℝ)) *
            ((-1 : ℝ) ^ (∑ t : Fin 7, j t) * ∏ t : Fin 7, ((d t).choose (j t) : ℝ)) := by
        intro j _
        have h1 : ∀ t : Fin 7,
            ((m t + j t).choose (m t) : ℝ) * ((c t).choose (m t + j t) : ℝ) =
              ((c t).choose (m t) : ℝ) * ((d t).choose (j t) : ℝ) := by
          intro t
          by_cases hjd : j t ≤ d t
          · rw [hd_add t]
            have hnat : (m t + j t).choose (m t) * (m t + d t).choose (m t + j t) =
                (m t + d t).choose (m t) * (d t).choose (j t) := by
              have hcm := Nat.choose_mul (n := m t + d t) (k := m t + j t) (s := m t)
                (Nat.le_add_right _ _)
              rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hcm
              rw [mul_comm, hcm]
            exact_mod_cast hnat
          · have := hd_add t
            have hlt1 : c t < m t + j t := by omega
            have hlt2 : d t < j t := by omega
            rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
            simp
        simp_rw [h1]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      have hfiber := Finset.sum_fiberwise_of_maps_to
        (s := Jset) (t := Finset.Iic M) (g := fun j : Fin 7 → ℕ ↦ ∑ t : Fin 7, j t)
        (fun j hj ↦ Finset.mem_Iic.mpr (Finset.mem_filter.mp hj).2)
        (fun j ↦ (-1 : ℝ) ^ (∑ t : Fin 7, j t) * ∏ t : Fin 7, ((d t).choose (j t) : ℝ))
      rw [← hfiber]
      have hvand : ∀ s ∈ Finset.Iic M,
          (∑ j ∈ Jset.filter (fun j ↦ ∑ t : Fin 7, j t = s),
            (-1 : ℝ) ^ (∑ t : Fin 7, j t) * ∏ t : Fin 7, ((d t).choose (j t) : ℝ)) =
          (-1 : ℝ) ^ s * (((∑ t : Fin 7, d t).choose s) : ℝ) := by
        intro s hs
        have hsM : s ≤ M := Finset.mem_Iic.mp hs
        have hfib_eq : Jset.filter (fun j ↦ ∑ t : Fin 7, j t = s) =
            (Fintype.piFinset fun _ : Fin 7 ↦ Finset.range (s + 1)).filter
              (fun j ↦ ∑ t : Fin 7, j t = s) := by
          ext j
          simp only [Finset.mem_filter, Jset]
          exact ⟨fun ⟨_, hjs⟩ ↦ ⟨mem_piFinset_range_succ_of_sum_le hjs.le, hjs⟩,
            fun ⟨_, hjs⟩ ↦
              ⟨⟨mem_piFinset_range_succ_of_sum_le (hjs.le.trans hsM), hjs.le.trans hsM⟩, hjs⟩⟩
        rw [hfib_eq]
        have hconst :
            (∑ j ∈ (Fintype.piFinset fun _ : Fin 7 ↦ Finset.range (s + 1)).filter
                (fun j ↦ ∑ t : Fin 7, j t = s),
              (-1 : ℝ) ^ (∑ t : Fin 7, j t) * ∏ t : Fin 7, ((d t).choose (j t) : ℝ)) =
            (-1 : ℝ) ^ s *
              ∑ j ∈ (Fintype.piFinset fun _ : Fin 7 ↦ Finset.range (s + 1)).filter
                  (fun j ↦ ∑ t : Fin 7, j t = s),
                ∏ t : Fin 7, ((d t).choose (j t) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [(Finset.mem_filter.mp hj).2]
        rw [hconst]
        congr 1
        exact_mod_cast sum_piFinset_choose_eq 7 d s
      rw [Finset.sum_congr rfl hvand]
      rcases Nat.eq_zero_or_pos M with rfl | hMpos
      · rw [show Finset.Iic (0 : ℕ) = {0} by ext x; simp]
        simp
      · have hsplit0 : Finset.Iic M = insert 0 (Finset.Icc 1 M) := by
          ext s; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit0, Finset.sum_insert (by simp)]
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        have halt := alternatingChoose_eq hd_pos hMpos
        have hneg : ∑ s ∈ Finset.Icc 1 M, (-1 : ℝ) ^ s * (((∑ t : Fin 7, d t).choose s) : ℝ) =
            -(∑ s ∈ Finset.Icc 1 M,
              (-1 : ℝ) ^ (s + 1) * (((∑ t : Fin 7, d t).choose s) : ℝ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [pow_succ]; ring
        rw [hneg, halt, pow_succ]
        ring
  · have heq : ¬ (c = m) := fun h ↦ hle (fun t ↦ by rw [h])
    simp only [heq, hle, ↓reduceIte]
    rw [not_forall] at hle
    obtain ⟨t₀, ht₀⟩ := hle
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
    rw [Nat.choose_eq_zero_of_lt (by omega : c t₀ < m t₀ + j t₀)]
    simp

/-- Joint Poisson$(1/2)$ limit for the 7-tuple $(X_{1, n}, \dots, X_{7, n})$:
$\lim_{n \to \infty} \Pr(\forall t \in \{0, \dots, 6\},\ X_{t+1, n} = m(t)) =
\prod_{t=0}^6 e^{-1/2} \frac{(1/2)^{m(t)}}{m(t)!}$. -/
theorem tendsto_probReal_joint_countProperType_eq (m : Fin 7 → ℕ) :
    Tendsto (fun n : ℕ ↦
        (uniformGroupoidMeasure n).real {op | ∀ t : Fin 7, countProperType n op t = m t})
      atTop
      (𝓝 (∏ t : Fin 7, (Real.exp (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ (m t) / ((m t)! : ℝ))))) := by
  classical
  let box (M : ℕ) : Finset (Fin 7 → ℕ) :=
    (Fintype.piFinset fun _ : Fin 7 ↦ Finset.range (M + 1)).filter
      (fun j ↦ ∑ t : Fin 7, j t ≤ M)
  let termLimit (j : Fin 7 → ℕ) : ℝ :=
    ∏ t : Fin 7, ((-1 : ℝ) ^ (j t) *
      (((m t + j t).choose (m t) : ℝ) * ((1 / 2 : ℝ) ^ (m t + j t) / ((m t + j t)! : ℝ))))
  have hterm_simp : ∀ j : Fin 7 → ℕ, termLimit j =
      (∏ t : Fin 7, ((1 / 2 : ℝ) ^ (m t) / ((m t)! : ℝ))) *
        ∏ t : Fin 7, ((-(1 / 2 : ℝ)) ^ (j t) / ((j t)! : ℝ)) := by
    intro j
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦
      neg_pow_choose_mul_pow_div_factorial (m t) (j t) (1 / 2 : ℝ)
  have hbox_sum : ∀ M : ℕ, ∑ j ∈ box M, termLimit j =
      (∏ t : Fin 7, ((1 / 2 : ℝ) ^ (m t) / ((m t)! : ℝ))) *
        ∑ s ∈ Finset.range (M + 1), (-(7 / 2 : ℝ)) ^ s / (s ! : ℝ) := by
    intro M
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := box M) (t := Finset.range (M + 1)) (g := fun j : Fin 7 → ℕ ↦ ∑ t : Fin 7, j t)
      (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
      termLimit
    rw [← hfiber, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsM : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hfib_eq : (box M).filter (fun j ↦ ∑ t : Fin 7, j t = s) =
        (Fintype.piFinset fun _ : Fin 7 ↦ Finset.range (s + 1)).filter
          (fun j ↦ ∑ t : Fin 7, j t = s) := by
      ext j
      simp only [Finset.mem_filter, box]
      exact ⟨fun ⟨_, hjs⟩ ↦ ⟨mem_piFinset_range_succ_of_sum_le hjs.le, hjs⟩,
        fun ⟨_, hjs⟩ ↦
          ⟨⟨mem_piFinset_range_succ_of_sum_le (hjs.le.trans hsM), hjs.le.trans hsM⟩, hjs⟩⟩
    rw [hfib_eq]
    simp_rw [hterm_simp, ← Finset.mul_sum, sum_piFinset_pow_div_factorial 7 s (-(1 / 2 : ℝ))]
    congr 1
    have h7 : ((7 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) = -(7 / 2 : ℝ) := by norm_num
    rw [h7]
  have hprod_tendsto : Tendsto (fun M : ℕ ↦ ∑ j ∈ box M, termLimit j) atTop
      (𝓝 (∏ t : Fin 7, (Real.exp (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ (m t) / ((m t)! : ℝ))))) := by
    simp_rw [hbox_sum]
    have hexp_has : HasSum (fun s : ℕ ↦ (-(7 / 2 : ℝ)) ^ s / (s ! : ℝ))
        (Real.exp (-(7 / 2 : ℝ))) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-(7 / 2 : ℝ))
    have hexp_lim : Tendsto
        (fun M : ℕ ↦ ∑ s ∈ Finset.range (M + 1), (-(7 / 2 : ℝ)) ^ s / (s ! : ℝ))
        atTop (𝓝 (Real.exp (-(7 / 2 : ℝ)))) :=
      hexp_has.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hmul := tendsto_const_nhds
      (x := ∏ t : Fin 7, ((1 / 2 : ℝ) ^ (m t) / ((m t)! : ℝ))) |>.mul hexp_lim
    have hlim_eq : (∏ t : Fin 7, ((1 / 2 : ℝ) ^ (m t) / ((m t)! : ℝ))) *
          Real.exp (-(7 / 2 : ℝ)) =
        ∏ t : Fin 7, (Real.exp (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ (m t) / ((m t)! : ℝ))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_nat_mul, mul_comm]
      congr 2; norm_num
    rwa [hlim_eq] at hmul
  rw [Metric.tendsto_atTop] at hprod_tendsto ⊢
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := hprod_tendsto (ε / 2) (half_pos hε)
  let K := max 1 M₀
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKM : M₀ ≤ 2 * K := by have := le_max_right 1 M₀; omega
  have hKM' : M₀ ≤ 2 * K - 1 := by have := le_max_right 1 M₀; omega
  let L := ∏ t : Fin 7, (Real.exp (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ (m t) / ((m t)! : ℝ)))
  have hlowK : L - ε / 2 < ∑ j ∈ box (2 * K - 1), termLimit j := by
    have := abs_sub_lt_iff.mp (hM₀ (2 * K - 1) hKM')
    linarith
  have hhiK : ∑ j ∈ box (2 * K), termLimit j < L + ε / 2 := by
    have := abs_sub_lt_iff.mp (hM₀ (2 * K) hKM)
    linarith
  let polySum (M n : ℕ) : ℝ :=
    ∑ j ∈ box M,
      (∏ t : Fin 7, ((-1 : ℝ) ^ (j t) * (((m t + j t).choose (m t) : ℝ)))) *
        typeVectorIntersectionSum (fun t ↦ m t + j t) n
  have hpoly_lim : ∀ M : ℕ, Tendsto (fun n : ℕ ↦ polySum M n) atTop
      (𝓝 (∑ j ∈ box M, termLimit j)) := fun M ↦
    tendsto_finset_sum_real _ fun j _ ↦ by
      have h1 := tendsto_const_nhds
        (x := ∏ t : Fin 7, ((-1 : ℝ) ^ (j t) * (((m t + j t).choose (m t) : ℝ))))
        |>.mul (tendsto_typeVectorIntersectionSum_eq (fun t ↦ m t + j t))
      have heq : (∏ t : Fin 7, ((-1 : ℝ) ^ (j t) * (((m t + j t).choose (m t) : ℝ)))) *
            (∏ t : Fin 7, ((1 / 2 : ℝ) ^ (m t + j t) / ((m t + j t)! : ℝ))) = termLimit j := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ ↦ by ring
      rwa [heq] at h1
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp ((hpoly_lim (2 * K - 1)).eventually (lt_mem_nhds hlowK))
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp ((hpoly_lim (2 * K)).eventually (gt_mem_nhds hhiK))
  have hpoly_id : ∀ M n : ℕ, polySum M n =
      (∑ op : Fin n → Fin n → Fin n,
        ∑ j ∈ box M,
          ∏ t : Fin 7, ((-1 : ℝ) ^ (j t) *
            (((m t + j t).choose (m t) : ℝ) *
              ((countProperType n op t).choose (m t + j t) : ℝ)))) /
        ((n ^ (n ^ 2) : ℕ) : ℝ) := by
    intro M n
    simp_rw [polySum, typeVectorIntersectionSum_def, mul_div_assoc', ← Finset.sum_div]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun op _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ by ring
  have hprob_id : ∀ n : ℕ,
      (uniformGroupoidMeasure n).real {op | ∀ t : Fin 7, countProperType n op t = m t} =
        (∑ op : Fin n → Fin n → Fin n,
          if (fun t : Fin 7 ↦ countProperType n op t) = m then (1 : ℝ) else 0) /
          ((n ^ (n ^ 2) : ℕ) : ℝ) := by
    intro n
    rw [uniformGroupoidMeasure_real_apply]
    have hcard : ((Finset.univ.filter (· ∈ {op : Fin n → Fin n → Fin n |
          ∀ t : Fin 7, countProperType n op t = m t})).card : ℝ) =
        ∑ op : Fin n → Fin n → Fin n,
          if (fun t : Fin 7 ↦ countProperType n op t) = m then (1 : ℝ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun op _ ↦ ?_
      simp only [Set.mem_ofPred_eq, ← funext_iff]
      split_ifs <;> simp
    rw [hcard]
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hnN₁ := hN₁ n (le_trans (le_max_left _ _) hn)
  have hnN₂ := hN₂ n (le_trans (le_max_right _ _) hn)
  have hbon_lo : polySum (2 * K - 1) n ≤
      (uniformGroupoidMeasure n).real {op | ∀ t : Fin 7, countProperType n op t = m t} := by
    rw [hpoly_id, hprob_id]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun op _ ↦ ?_) (Nat.cast_nonneg _)
    rw [vectorBonferroni_eval]
    split_ifs with heq hle
    · exact le_rfl
    · have hpow : (-1 : ℝ) ^ (2 * K - 1) = -1 := Odd.neg_one_pow ⟨K - 1, by omega⟩
      rw [hpow]
      have hnonneg : (0 : ℝ) ≤ (∏ t : Fin 7, ((countProperType n op t).choose (m t) : ℝ)) *
          (((∑ t : Fin 7, (countProperType n op t - m t)) - 1).choose (2 * K - 1) : ℝ) := by
        positivity
      nlinarith
    · exact le_rfl
  have hbon_hi :
      (uniformGroupoidMeasure n).real {op | ∀ t : Fin 7, countProperType n op t = m t} ≤
        polySum (2 * K) n := by
    rw [hpoly_id, hprob_id]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun op _ ↦ ?_) (Nat.cast_nonneg _)
    rw [vectorBonferroni_eval]
    split_ifs with heq hle
    · exact le_rfl
    · have hpow : (-1 : ℝ) ^ (2 * K) = 1 := Even.neg_one_pow ⟨K, by ring⟩
      rw [hpow]
      have hnonneg : (0 : ℝ) ≤ (∏ t : Fin 7, ((countProperType n op t).choose (m t) : ℝ)) *
          (((∑ t : Fin 7, (countProperType n op t - m t)) - 1).choose (2 * K) : ℝ) := by
        positivity
      nlinarith
    · exact le_rfl
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

/-- **Cauchy product of Poisson$(1/2)$ distributions**: for every `r m : ℕ`,
$\sum_{f_1 + \cdots + f_r = m} \prod_{i=1}^r \left(e^{-1/2} \frac{(1/2)^{f_i}}{f_i!}\right) =
e^{-r/2} \frac{(r/2)^m}{m!}$. -/
theorem cauchyProduct_poisson_half (r m : ℕ) :
    ∑ f ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.range (m + 1)).filter
        (fun f ↦ ∑ i : Fin r, f i = m),
      ∏ i : Fin r, (Real.exp (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ (f i) / ((f i)! : ℝ))) =
    Real.exp (-((r : ℝ) / 2)) * (((r : ℝ) / 2) ^ m / (m ! : ℝ)) := by
  have hexp : (∏ _i : Fin r, Real.exp (-(1 / 2 : ℝ))) = Real.exp (-((r : ℝ) / 2)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    congr 1; ring
  have hterm : ∀ f : Fin r → ℕ,
      (∏ i : Fin r, (Real.exp (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ (f i) / ((f i)! : ℝ)))) =
        Real.exp (-((r : ℝ) / 2)) * ∏ i : Fin r, ((1 / 2 : ℝ) ^ (f i) / ((f i)! : ℝ)) := by
    intro f
    rw [Finset.prod_mul_distrib, hexp]
  simp_rw [hterm, ← Finset.mul_sum, sum_piFinset_pow_div_factorial r m (1 / 2 : ℝ)]
  congr 2; ring

/-- 7-fold Cauchy product of Poisson$(1/2)$ distributions: the convolution of seven independent
Poisson$(1/2)$ distributions is Poisson$(7/2)$. -/
theorem cauchyProduct_seven_poisson_half (m : ℕ) :
    ∑ f ∈ (Fintype.piFinset fun _ : Fin 7 ↦ Finset.range (m + 1)).filter
        (fun f ↦ ∑ t : Fin 7, f t = m),
      ∏ t : Fin 7, (Real.exp (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ (f t) / ((f t)! : ℝ))) =
    Real.exp (-(7 / 2 : ℝ)) * ((7 / 2 : ℝ) ^ m / (m ! : ℝ)) := by
  have h7 : ((7 : ℕ) : ℝ) = 7 := by norm_num
  simpa [h7] using cauchyProduct_poisson_half 7 m

/-- Asymptotic distribution of the sum of proper-type counts $\sum_{t=0}^6 X_{t+1, n}$ is
Poisson$(7/2)$ for every `m : ℕ`. -/
theorem tendsto_probReal_sum_proper_eq (m : ℕ) :
    Tendsto (fun n : ℕ ↦
        (uniformGroupoidMeasure n).real {op | ∑ t : Fin 7, countProperType n op t = m})
      atTop (𝓝 (Real.exp (-(7 / 2 : ℝ)) * ((7 / 2 : ℝ) ^ m / (m ! : ℝ)))) := by
  classical
  let F := (Fintype.piFinset fun _ : Fin 7 ↦ Finset.range (m + 1)).filter
    (fun f ↦ ∑ t : Fin 7, f t = m)
  have hdecomp : ∀ n : ℕ,
      (uniformGroupoidMeasure n).real {op | ∑ t : Fin 7, countProperType n op t = m} =
        ∑ f ∈ F, (uniformGroupoidMeasure n).real
          {op | ∀ t : Fin 7, countProperType n op t = f t} := by
    intro n
    rw [uniformGroupoidMeasure_real_apply]
    simp_rw [uniformGroupoidMeasure_real_apply]
    rw [← Finset.sum_div]
    congr 1
    have hbi : F.biUnion (fun f ↦ Finset.univ.filter (fun op : Fin n → Fin n → Fin n ↦
          ∀ t : Fin 7, countProperType n op t = f t)) =
        Finset.univ.filter (fun op : Fin n → Fin n → Fin n ↦
          ∑ t : Fin 7, countProperType n op t = m) := by
      ext op
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, F]
      exact ⟨fun ⟨f, hf, hop⟩ ↦ by simp_rw [hop]; exact hf.2,
        fun hop ↦ ⟨fun t ↦ countProperType n op t,
          ⟨mem_piFinset_range_succ_of_sum_le hop.le, hop⟩, fun _ ↦ rfl⟩⟩
    have hdisj : (F : Set (Fin 7 → ℕ)).PairwiseDisjoint (fun f ↦ Finset.univ.filter
        (fun op : Fin n → Fin n → Fin n ↦ ∀ t : Fin 7, countProperType n op t = f t)) := by
      intro f₁ _ f₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro op hop₁ hop₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hop₁ hop₂
      apply hne; funext t; exact (hop₁ t).symm.trans (hop₂ t)
    have hcard : (Finset.univ.filter (· ∈ {op : Fin n → Fin n → Fin n |
          ∑ t : Fin 7, countProperType n op t = m})).card =
        ∑ f ∈ F, (Finset.univ.filter (· ∈ {op : Fin n → Fin n → Fin n |
          ∀ t : Fin 7, countProperType n op t = f t})).card := by
      change (Finset.univ.filter (fun op : Fin n → Fin n → Fin n ↦
          ∑ t : Fin 7, countProperType n op t = m)).card =
        ∑ f ∈ F, (Finset.univ.filter (fun op : Fin n → Fin n → Fin n ↦
          ∀ t : Fin 7, countProperType n op t = f t)).card
      rw [← hbi, Finset.card_biUnion hdisj]
    exact_mod_cast hcard
  simp_rw [hdecomp]
  rw [← cauchyProduct_seven_poisson_half m]
  exact tendsto_finset_sum_real F fun f _ ↦ tendsto_probReal_joint_countProperType_eq f

/-- Asymptotic distribution of the total deficient 2-set count $X_n$ is Poisson$(7/2)$ for every
`m : ℕ`. -/
theorem tendsto_probReal_countDeficientTwo_eq (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (uniformGroupoidMeasure n).real {op | countDeficientTwo n op = m})
      atTop (𝓝 (Real.exp (-(7 / 2 : ℝ)) * ((7 / 2 : ℝ) ^ m / (m ! : ℝ)))) := by
  have hsum := (tendsto_probReal_countDeficientTwo_eq_sub_sum_proper m).add
    (tendsto_probReal_sum_proper_eq m)
  rw [zero_add] at hsum
  refine hsum.congr fun n ↦ ?_
  ring

/-- Marginal Poisson$(1/2)$ distribution of each proper-type count $X_{t+1, n}$
($t \in \{0, \dots, 6\}$):
$\lim_{n \to \infty} \Pr(X_{t+1, n} = m) = e^{-1/2} \frac{(1/2)^m}{m!}$. -/
theorem tendsto_probReal_countProperType_eq (t : Fin 7) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (uniformGroupoidMeasure n).real {op | countProperType n op t = m})
      atTop (𝓝 (Real.exp (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ m / (m ! : ℝ)))) := by
  classical
  have h1 : ∀ (k n : ℕ),
      typeVectorIntersectionSum (fun s : Fin 7 ↦ if s = t then k else 0) n =
        (∑ op : Fin n → Fin n → Fin n, ((countProperType n op t).choose k : ℝ)) /
          ((n ^ (n ^ 2) : ℕ) : ℝ) := by
    intro k n
    rw [typeVectorIntersectionSum_def]
    congr 1
    refine Finset.sum_congr rfl fun op _ ↦ ?_
    rw [Finset.prod_eq_single t]
    · simp
    · intro s _ hne; simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ t))
  have hlim1 : ∀ k : ℕ, Tendsto (fun n : ℕ ↦
        (∑ op : Fin n → Fin n → Fin n, ((countProperType n op t).choose k : ℝ)) /
          ((n ^ (n ^ 2) : ℕ) : ℝ))
      atTop (𝓝 ((1 / 2 : ℝ) ^ k / (k ! : ℝ))) := by
    intro k
    simp_rw [← h1 k]
    have h0 := tendsto_typeVectorIntersectionSum_eq (fun s : Fin 7 ↦ if s = t then k else 0)
    have hprod : (∏ s : Fin 7, ((1 / 2 : ℝ) ^ (if s = t then k else 0) /
          (((if s = t then k else 0) : ℕ)! : ℝ))) = (1 / 2 : ℝ) ^ k / (k ! : ℝ) := by
      rw [Finset.prod_eq_single t]
      · simp
      · intro s _ hne; simp [hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ t))
    rwa [hprod] at h0
  have hseries : Tendsto (fun N : ℕ ↦
        ∑ j ∈ Finset.range N,
          (-1 : ℝ) ^ j * (((m + j).choose m : ℝ) * ((1 / 2 : ℝ) ^ (m + j) / ((m + j)! : ℝ))))
      atTop (𝓝 (Real.exp (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ m / (m ! : ℝ)))) := by
    have h0 : HasSum (fun j : ℕ ↦ (-(1 / 2 : ℝ)) ^ j / (j ! : ℝ))
        (Real.exp (-(1 / 2 : ℝ))) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-(1 / 2 : ℝ))
    have hmul := tendsto_const_nhds (x := (1 / 2 : ℝ) ^ m / (m ! : ℝ)) |>.mul h0.tendsto_sum_nat
    rw [mul_comm _ (Real.exp (-(1 / 2 : ℝ)))] at hmul
    refine hmul.congr fun N ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦
      (neg_pow_choose_mul_pow_div_factorial m j (1 / 2 : ℝ)).symm
  rw [Metric.tendsto_atTop] at hseries ⊢
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := hseries (ε / 2) (half_pos hε)
  let K := max 1 M₀
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKM : M₀ ≤ 2 * K := by have := le_max_right 1 M₀; omega
  have hKM' : M₀ ≤ 2 * K + 1 := by have := le_max_right 1 M₀; omega
  let L := Real.exp (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ m / (m ! : ℝ))
  have hlowK : L - ε / 2 <
      ∑ j ∈ Finset.range (2 * K),
        (-1 : ℝ) ^ j *
          (((m + j).choose m : ℝ) * ((1 / 2 : ℝ) ^ (m + j) / ((m + j)! : ℝ))) := by
    have := abs_sub_lt_iff.mp (hM₀ (2 * K) hKM)
    linarith
  have hhiK :
      ∑ j ∈ Finset.range (2 * K + 1),
        (-1 : ℝ) ^ j *
          (((m + j).choose m : ℝ) * ((1 / 2 : ℝ) ^ (m + j) / ((m + j)! : ℝ))) <
        L + ε / 2 := by
    have := abs_sub_lt_iff.mp (hM₀ (2 * K + 1) hKM')
    linarith
  let poly1 (R n : ℕ) : ℝ :=
    ∑ j ∈ Finset.range R,
      (-1 : ℝ) ^ j * (((m + j).choose m : ℝ) *
        ((∑ op : Fin n → Fin n → Fin n, ((countProperType n op t).choose (m + j) : ℝ)) /
          ((n ^ (n ^ 2) : ℕ) : ℝ)))
  have hpoly1_lim : ∀ R : ℕ, Tendsto (fun n : ℕ ↦ poly1 R n) atTop
      (𝓝 (∑ j ∈ Finset.range R,
        (-1 : ℝ) ^ j * (((m + j).choose m : ℝ) *
          ((1 / 2 : ℝ) ^ (m + j) / ((m + j)! : ℝ))))) := fun R ↦
    tendsto_finset_sum_real _ fun j _ ↦
      tendsto_const_nhds.mul (tendsto_const_nhds.mul (hlim1 (m + j)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((hpoly1_lim (2 * K)).eventually (lt_mem_nhds hlowK))
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp ((hpoly1_lim (2 * K + 1)).eventually (gt_mem_nhds hhiK))
  have heval1 : ∀ (M c : ℕ),
      (∑ j ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ j * (((m + j).choose m : ℝ) * (c.choose (m + j) : ℝ))) =
        if c = m then 1
        else if m < c then
          (c.choose m : ℝ) * ((-1 : ℝ) ^ M * ((c - m - 1).choose M : ℝ))
        else 0 := by
    intro M c
    by_cases hlt : c < m
    · have hne : c ≠ m := by omega
      have hgt : ¬ m < c := by omega
      simp only [hne, hgt, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Nat.choose_eq_zero_of_lt (by omega : c < m + j)]
      simp
    · by_cases heq : c = m
      · subst heq
        simp only [↓reduceIte]
        rw [Finset.sum_range_succ']
        simp only [add_zero, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
        have h0 : ∑ k ∈ Finset.range M,
            (-1 : ℝ) ^ (k + 1) *
              (((c + (k + 1)).choose c : ℝ) * (c.choose (c + (k + 1)) : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [Nat.choose_eq_zero_of_lt (by omega : c < c + (k + 1))]
          simp
        rw [h0, zero_add]
      · have hgt : m < c := by omega
        simp only [heq, hgt, ↓reduceIte]
        have hd : 1 ≤ c - m := by omega
        have hterm : ∀ j ∈ Finset.range (M + 1),
            (-1 : ℝ) ^ j * (((m + j).choose m : ℝ) * (c.choose (m + j) : ℝ)) =
              (c.choose m : ℝ) * ((-1 : ℝ) ^ j * ((c - m).choose j : ℝ)) := by
          intro j _
          by_cases hj : j ≤ c - m
          · have hnat : (m + j).choose m * c.choose (m + j) = c.choose m * (c - m).choose j := by
              have hcm := Nat.choose_mul (n := c) (k := m + j) (s := m) (Nat.le_add_right m j)
              rw [Nat.add_sub_cancel_left] at hcm
              rw [mul_comm, hcm]
            have hr : (((m + j).choose m : ℝ) * (c.choose (m + j) : ℝ)) =
                (c.choose m : ℝ) * ((c - m).choose j : ℝ) := by exact_mod_cast hnat
            rw [hr]; ring
          · rw [Nat.choose_eq_zero_of_lt (by omega : c < m + j),
              Nat.choose_eq_zero_of_lt (by omega : c - m < j)]
            simp
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        congr 1
        rcases Nat.eq_zero_or_pos M with rfl | hM
        · simp
        · have hsplit0 : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsplit0, Finset.sum_insert (by simp)]
          simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
          have halt := alternatingChoose_eq hd hM
          have hneg : ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ k * ((c - m).choose k : ℝ) =
              -(∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k + 1) * ((c - m).choose k : ℝ)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [pow_succ]; ring
          rw [hneg, halt, pow_succ]
          ring
  have hpoly1_id : ∀ R n : ℕ, poly1 R n =
      (∑ op : Fin n → Fin n → Fin n,
        ∑ j ∈ Finset.range R,
          (-1 : ℝ) ^ j *
            (((m + j).choose m : ℝ) * ((countProperType n op t).choose (m + j) : ℝ))) /
        ((n ^ (n ^ 2) : ℕ) : ℝ) := by
    intro R n
    simp_rw [poly1, mul_div_assoc', ← Finset.sum_div]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  have hprob1_id : ∀ n : ℕ,
      (uniformGroupoidMeasure n).real {op | countProperType n op t = m} =
        (∑ op : Fin n → Fin n → Fin n,
          if countProperType n op t = m then (1 : ℝ) else 0) /
          ((n ^ (n ^ 2) : ℕ) : ℝ) := by
    intro n
    rw [uniformGroupoidMeasure_real_apply]
    have hcard : ((Finset.univ.filter (· ∈ {op : Fin n → Fin n → Fin n |
          countProperType n op t = m})).card : ℝ) =
        ∑ op : Fin n → Fin n → Fin n,
          if countProperType n op t = m then (1 : ℝ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun op _ ↦ ?_
      simp only [Set.mem_ofPred_eq]
      split_ifs <;> simp
    rw [hcard]
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hnN₁ := hN₁ n (le_trans (le_max_left _ _) hn)
  have hnN₂ := hN₂ n (le_trans (le_max_right _ _) hn)
  have hlo1 : poly1 (2 * K) n ≤
      (uniformGroupoidMeasure n).real {op | countProperType n op t = m} := by
    rw [hpoly1_id, hprob1_id, show 2 * K = (2 * K - 1) + 1 by omega]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun op _ ↦ ?_) (Nat.cast_nonneg _)
    rw [heval1 (2 * K - 1)]
    split_ifs with heq hgt
    · exact le_rfl
    · have hpow : (-1 : ℝ) ^ (2 * K - 1) = -1 := Odd.neg_one_pow ⟨K - 1, by omega⟩
      rw [hpow]
      have hnonneg : (0 : ℝ) ≤ ((countProperType n op t).choose m : ℝ) *
          ((countProperType n op t - m - 1).choose (2 * K - 1) : ℝ) := by positivity
      nlinarith
    · exact le_rfl
  have hhi1 :
      (uniformGroupoidMeasure n).real {op | countProperType n op t = m} ≤
        poly1 (2 * K + 1) n := by
    rw [hpoly1_id, hprob1_id]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun op _ ↦ ?_) (Nat.cast_nonneg _)
    rw [heval1 (2 * K)]
    split_ifs with heq hgt
    · exact le_rfl
    · have hpow : (-1 : ℝ) ^ (2 * K) = 1 := Even.neg_one_pow ⟨K, by ring⟩
      rw [hpow]
      have hnonneg : (0 : ℝ) ≤ ((countProperType n op t).choose m : ℝ) *
          ((countProperType n op t - m - 1).choose (2 * K) : ℝ) := by positivity
      nlinarith
    · exact le_rfl
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

/-- **Single proper-type existence probability**: for every proper type `t : Fin 7`
($T_1, \dots, T_7$),
$\lim_{n \to \infty} \Pr(X_{t+1, n} \ge 1) = 1 - \frac{1}{\sqrt{e}} \in (0.3934, 0.3935)$. -/
theorem tendsto_probReal_countProperType_pos (t : Fin 7) :
    Tendsto (fun n : ℕ ↦ (uniformGroupoidMeasure n).real {op | 1 ≤ countProperType n op t})
      atTop (𝓝 (1 - 1 / Real.sqrt (Real.exp 1))) := by
  have hcompl : ∀ n : ℕ,
      (uniformGroupoidMeasure n).real {op | 1 ≤ countProperType n op t} =
        1 - (uniformGroupoidMeasure n).real {op | countProperType n op t = 0} := by
    intro n
    have hset : {op : Fin n → Fin n → Fin n | 1 ≤ countProperType n op t} =
        {op : Fin n → Fin n → Fin n | countProperType n op t = 0}ᶜ := by
      ext op
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      omega
    rw [hset, measureReal_compl (Set.Finite.measurableSet (Set.toFinite _)), probReal_univ]
  simp_rw [hcompl]
  rw [← one_sub_exp_neg_half_eq]
  have h0 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_probReal_countProperType_eq t 0)
  simpa using h0

/-- **Mutual asymptotic independence** of $(X_{1, n}, \dots, X_{7, n})$: for every multiplicity
vector `m : Fin 7 → ℕ`, the difference between the joint probability and the product of the seven
marginal probabilities converges to $0$ as $n \to \infty$. -/
theorem tendsto_probReal_joint_eq_prod_marginals (m : Fin 7 → ℕ) :
    Tendsto (fun n : ℕ ↦
        (uniformGroupoidMeasure n).real {op | ∀ t : Fin 7, countProperType n op t = m t} -
          ∏ t : Fin 7, (uniformGroupoidMeasure n).real {op | countProperType n op t = m t})
      atTop (𝓝 0) := by
  have hprod : Tendsto (fun n : ℕ ↦
        ∏ t : Fin 7, (uniformGroupoidMeasure n).real {op | countProperType n op t = m t})
      atTop
      (𝓝 (∏ t : Fin 7, (Real.exp (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ (m t) / ((m t)! : ℝ))))) :=
    tendsto_finset_prod_real Finset.univ fun t _ ↦ tendsto_probReal_countProperType_eq t (m t)
  have hdiff := (tendsto_probReal_joint_countProperType_eq m).sub hprod
  rwa [sub_self] at hdiff

end PoissonIndependence

end Papers.arxiv_2407_16766
