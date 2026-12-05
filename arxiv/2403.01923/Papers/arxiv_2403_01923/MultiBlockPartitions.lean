module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. G. Karthick Babu, Ranjan Bera, B. Sury,
   "Linear Congruences and a Conjecture of Bibak", arXiv:2403.01923,
   https://arxiv.org/abs/2403.01923. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Papers.arxiv_2403_01923.Partitions

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Multi-Block Restricted Partition Generating Product (Section 5)

This module formalizes the multi-block bivariate formal power series generating product
$\prod_{i=0}^{t-1} \prod_{a \in A_i} (1 - z_i q^a)^{-1}$ used in the proof of Theorem 3,
for arbitrary sets $A_0, \dots, A_{t-1} \subseteq \mathbb{Z}_{>0}$ of positive integers, under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2403.01923».blockMonom`: exponent tuple for $z_0^{k_0} \cdots z_{t-1}^{k_{t-1}}
  q^b$.
* `Papers.«arxiv-2403.01923».multiBlockPartGenSeries`: formal infinite product
  $\prod_{i=0}^{t-1} \prod_{a \in A_i} (1 - z_i q^a)^{-1}$ in `MvPowerSeries (Fin t ⊕ Unit) ℤ`.
* `Papers.«arxiv-2403.01923».multiBlockPartCount`: count of partitions of $b$ across $t$ blocks
  with $k_i$ parts from $A_i$ in block $i$.
* `Papers.«arxiv-2403.01923».coeff_multiBlockPartGenSeries`: exact coefficient extraction
  identifying `MvPowerSeries.coeff (blockMonom ks b) (multiBlockPartGenSeries A)` with
  `multiBlockPartCount A ks b`.
-/

public section

namespace Papers.arxiv_2403_01923

open Finset
open scoped MvPowerSeries.WithPiTopology Topology

/-- Exponent tuple on `Fin t ⊕ Unit` representing $z_0^{k_0} \cdots z_{t-1}^{k_{t-1}} q^b$. -/
noncomputable def blockMonom {t : ℕ} (ks : Fin t → ℕ) (b : ℕ) : Fin t ⊕ Unit →₀ ℕ :=
  (∑ i : Fin t, Finsupp.single (Sum.inl i) (ks i)) + Finsupp.single (Sum.inr ()) b

/-- Definitional unfolding of `blockMonom`. -/
theorem blockMonom_def {t : ℕ} (ks : Fin t → ℕ) (b : ℕ) :
    blockMonom ks b =
      (∑ i : Fin t, Finsupp.single (Sum.inl i) (ks i)) + Finsupp.single (Sum.inr ()) b := by
  rw [blockMonom]

/-- Evaluation of `blockMonom ks b` at block coordinate `Sum.inl i`. -/
@[simp, grind =]
theorem blockMonom_apply_inl {t : ℕ} (ks : Fin t → ℕ) (b : ℕ) (i : Fin t) :
    blockMonom ks b (Sum.inl i) = ks i := by
  classical
  simp [blockMonom, Finsupp.single_apply]

/-- Evaluation of `blockMonom ks b` at degree coordinate `Sum.inr ()`. -/
@[simp, grind =]
theorem blockMonom_apply_inr {t : ℕ} (ks : Fin t → ℕ) (b : ℕ) :
    blockMonom ks b (Sum.inr ()) = b := by
  classical
  simp [blockMonom]

/-- Multi-block generating series $\prod_{i=0}^{t-1} \prod_{a \in A_i} (1 - z_i q^a)^{-1}$ in
`MvPowerSeries (Fin t ⊕ Unit) ℤ` for $t$ partition blocks drawn from $A_0, \dots, A_{t-1}$. -/
noncomputable def multiBlockPartGenSeries {t : ℕ} (A : Fin t → Set ℕ) :
    MvPowerSeries (Fin t ⊕ Unit) ℤ :=
  ∏ i : Fin t, ∏' x : A i,
    MvPowerSeries.invOfUnit
      (1 - MvPowerSeries.monomial
        (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr ()) x.1) (1 : ℤ)) 1

/-- Definitional unfolding of `multiBlockPartGenSeries`. -/
theorem multiBlockPartGenSeries_def {t : ℕ} (A : Fin t → Set ℕ) :
    multiBlockPartGenSeries A =
      ∏ i : Fin t, ∏' x : A i,
        MvPowerSeries.invOfUnit
          (1 - MvPowerSeries.monomial
            (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr ()) x.1) (1 : ℤ)) 1 := by
  rw [multiBlockPartGenSeries]

/-- Number of partitions of $b \in \mathbb{N}$ across $t$ blocks such that block $i$ consists of
$k_i$ parts from $A_i$. -/
noncomputable def multiBlockPartCount {t : ℕ} (A : Fin t → Set ℕ) (ks : Fin t → ℕ)
    (b : ℕ) : ℕ :=
  Nat.card {p : (i : Fin t) → Σ s : ℕ, Nat.Partition s //
    (∀ i, (p i).2.parts.card = ks i ∧ ∀ x ∈ (p i).2.parts, x ∈ A i) ∧ ∑ i, (p i).1 = b}

/-- Definitional unfolding of `multiBlockPartCount`. -/
theorem multiBlockPartCount_def {t : ℕ} (A : Fin t → Set ℕ) (ks : Fin t → ℕ) (b : ℕ) :
    multiBlockPartCount A ks b =
      Nat.card {p : (i : Fin t) → Σ s : ℕ, Nat.Partition s //
        (∀ i, (p i).2.parts.card = ks i ∧ ∀ x ∈ (p i).2.parts, x ∈ A i) ∧ ∑ i, (p i).1 = b} := by
  rw [multiBlockPartCount]

private lemma finset_sum_finsupp_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

/-- **Multi-block generating function identity (Section 5)**: for $t \in \mathbb{N}$, sets
$A_0, \dots, A_{t-1} \subseteq \mathbb{Z}_{>0}$, part counts $k_0, \dots, k_{t-1} \in \mathbb{N}$,
and total sum $b \in \mathbb{N}$, the coefficient of $z_0^{k_0} \cdots z_{t-1}^{k_{t-1}} q^b$ in
$\prod_{i=0}^{t-1} \prod_{a \in A_i} (1 - z_i q^a)^{-1}$ equals `multiBlockPartCount A ks b`. -/
theorem coeff_multiBlockPartGenSeries {t : ℕ} {A : Fin t → Set ℕ}
    (hA : ∀ i, ∀ x ∈ A i, 0 < x) (ks : Fin t → ℕ) (b : ℕ) :
    MvPowerSeries.coeff (blockMonom ks b) (multiBlockPartGenSeries A) =
      (multiBlockPartCount A ks b : ℤ) := by
  classical
  let emb (i : Fin t) : (Fin 2 →₀ ℕ) →+ (Fin t ⊕ Unit →₀ ℕ) :=
    { toFun := fun u ↦ Finsupp.single (Sum.inl i) (u 0) + Finsupp.single (Sum.inr ()) (u 1)
      map_zero' := by simp
      map_add' := fun u v ↦ by
        ext k
        rcases k with j | ⟨⟩
        · by_cases hj : i = j <;> simp [hj]
        · simp }
  have hemb_inl : ∀ (i j : Fin t) (u : Fin 2 →₀ ℕ),
      (emb i u) (Sum.inl j) = if i = j then u 0 else 0 := fun i j u ↦ by
    by_cases hij : i = j
    · subst hij; simp [emb]
    · simp [emb, hij]
  have hemb_inr : ∀ (i : Fin t) (u : Fin 2 →₀ ℕ), (emb i u) (Sum.inr ()) = u 1 := fun i u ↦ by
    simp [emb]
  have hemb_inj : ∀ i : Fin t, Function.Injective (emb i) := fun i u v huv ↦ by
    ext k; fin_cases k
    · simpa [hemb_inl] using congrArg (fun w : Fin t ⊕ Unit →₀ ℕ ↦ w (Sum.inl i)) huv
    · simpa [hemb_inr] using congrArg (fun w : Fin t ⊕ Unit →₀ ℕ ↦ w (Sum.inr ())) huv
  have hemb_single : ∀ (i : Fin t) (x : ℕ),
      emb i (bivarMonom 1 x) =
        Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr ()) x := fun i x ↦ by
    simp [emb]
  let blockFactor (i : Fin t) : MvPowerSeries (Fin t ⊕ Unit) ℤ :=
    ∏' x : A i,
      MvPowerSeries.invOfUnit (1 - MvPowerSeries.monomial (emb i (bivarMonom 1 x.1)) (1 : ℤ)) 1
  have hfactor_coeff : ∀ (i : Fin t) (e : Fin t ⊕ Unit →₀ ℕ),
      MvPowerSeries.coeff e (blockFactor i) =
        if e = emb i (bivarMonom (e (Sum.inl i)) (e (Sum.inr ()))) then
          (restrictedPartCount (A i) (e (Sum.inl i)) (e (Sum.inr ())) : ℤ)
        else 0 := by
    intro i e
    let f : A i → MvPowerSeries (Fin t ⊕ Unit) ℤ := fun x ↦
      MvPowerSeries.invOfUnit (1 - MvPowerSeries.monomial (emb i (bivarMonom 1 x.1)) (1 : ℤ)) 1
    let s_of : (Fin t ⊕ Unit →₀ ℕ) → Finset (A i) := fun e' ↦
      (Finset.Icc 1 (e' (Sum.inr ()))).subtype (· ∈ A i)
    have htrunc := tprod_mvPowerSeries_coeff_eq f s_of (fun e' x hx ↦ by
      have hx_pos : 0 < x.1 := hA i x.1 x.2
      have hgt : e' (Sum.inr ()) < x.1 := by
        rw [Finset.mem_subtype, Finset.mem_Icc] at hx
        have hxA := x.2
        omega
      have hm : emb i (bivarMonom 1 x.1) ≠ 0 := fun h ↦ by
        have := congrArg (fun w : Fin t ⊕ Unit →₀ ℕ ↦ w (Sum.inl i)) h
        rw [hemb_inl, ite_eq_left rfl] at this
        simp at this
      refine ⟨?_, fun u hu hu0 ↦ ?_⟩
      · dsimp only [f]
        rw [coeff_invOfUnit_one_sub_monomial _ hm, ite_eq_left ⟨0, by simp⟩]
      · dsimp only [f]
        rw [coeff_invOfUnit_one_sub_monomial _ hm]
        refine ite_eq_right ?_
        rintro ⟨r, hr⟩
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · rw [zero_smul] at hr; exact hu0 hr
        · have hu_ev := congrArg (fun w : Fin t ⊕ Unit →₀ ℕ ↦ w (Sum.inr ())) hr
          rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hemb_inr, bivarMonom_apply_one]
            at hu_ev
          have hle : u (Sum.inr ()) ≤ e' (Sum.inr ()) := hu (Sum.inr ())
          nlinarith) e
    change MvPowerSeries.coeff e (∏' x : A i, f x) = _
    rw [htrunc]
    set S : Finset (A i) := s_of e
    by_cases hform : e = emb i (bivarMonom (e (Sum.inl i)) (e (Sum.inr ())))
    · rw [ite_eq_left hform]
      have hprod_eval :
          MvPowerSeries.coeff (emb i (bivarMonom (e (Sum.inl i)) (e (Sum.inr ()))))
            (∏ x ∈ S, f x) =
          MvPowerSeries.coeff (bivarMonom (e (Sum.inl i)) (e (Sum.inr ())))
            (∏ y ∈ (Finset.Icc 1 (e (Sum.inr ()))).filter (· ∈ A i),
              MvPowerSeries.invOfUnit
                (1 - MvPowerSeries.monomial (bivarMonom 1 y) (1 : ℤ)) 1) := by
        let T := (Finset.Icc 1 (e (Sum.inr ()))).filter (· ∈ A i)
        have hS_eq : (∏ x ∈ S, f x) =
            ∏ y ∈ T, MvPowerSeries.invOfUnit
              (1 - MvPowerSeries.monomial (emb i (bivarMonom 1 y)) (1 : ℤ)) 1 :=
          Finset.prod_subtype_eq_prod_filter (fun y ↦ MvPowerSeries.invOfUnit
            (1 - MvPowerSeries.monomial (emb i (bivarMonom 1 y)) (1 : ℤ)) 1)
        rw [hS_eq, ← Finset.prod_coe_sort T, ← Finset.prod_coe_sort T, MvPowerSeries.coeff_prod,
          MvPowerSeries.coeff_prod]
        let U := (Finset.univ : Finset T).finsuppAntidiag
          (bivarMonom (e (Sum.inl i)) (e (Sum.inr ())))
        let V := (Finset.univ : Finset T).finsuppAntidiag
          (emb i (bivarMonom (e (Sum.inl i)) (e (Sum.inr ()))))
        have hV_split : ∑ v ∈ V, ∏ y : T, MvPowerSeries.coeff (v y)
            (MvPowerSeries.invOfUnit
              (1 - MvPowerSeries.monomial (emb i (bivarMonom 1 y.1)) (1 : ℤ)) 1) =
            ∑ v ∈ V.filter (fun v ↦ ∀ y : T, ∃ u : Fin 2 →₀ ℕ, v y = emb i u),
              ∏ y : T, MvPowerSeries.coeff (v y)
                (MvPowerSeries.invOfUnit
                  (1 - MvPowerSeries.monomial (emb i (bivarMonom 1 y.1)) (1 : ℤ)) 1) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hv : ∀ y : T, ∃ u : Fin 2 →₀ ℕ, v y = emb i u
          · rw [ite_eq_left hv]
          · rw [ite_eq_right hv]
            push Not at hv
            obtain ⟨y₀, hy₀⟩ := hv
            refine Finset.prod_eq_zero (Finset.mem_univ y₀) ?_
            have hm0 : emb i (bivarMonom 1 y₀.1) ≠ 0 := fun h ↦ by
              have := congrArg (fun w : Fin t ⊕ Unit →₀ ℕ ↦ w (Sum.inl i)) h
              rw [hemb_inl, ite_eq_left rfl] at this
              simp at this
            rw [coeff_invOfUnit_one_sub_monomial _ hm0, ite_eq_right]
            rintro ⟨r, hr⟩
            exact hy₀ (r • bivarMonom 1 y₀.1) (by rw [hr, map_nsmul])
        rw [hV_split]
        refine Finset.sum_nbij'
          (fun v ↦ Finsupp.equivFunOnFinite.symm fun y : T ↦
            bivarMonom ((v y) (Sum.inl i)) ((v y) (Sum.inr ())))
          (fun u ↦ Finsupp.equivFunOnFinite.symm fun y : T ↦ emb i (u y)) ?_ ?_ ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_filter] at hv
          simp only [V, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true,
            Finsupp.equivFunOnFinite_symm_apply_apply] at hv ⊢
          have hsum_v :
              (∑ y : T, emb i (bivarMonom ((v y) (Sum.inl i)) ((v y) (Sum.inr ())))) =
                ∑ y : T, v y := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            obtain ⟨u, hu⟩ := hv.2 y
            rw [hu, hemb_inl, ite_eq_left rfl, hemb_inr]
            congr 1
            ext k; fin_cases k <;> simp
          have hsum_emb :
              (∑ y : T, emb i (bivarMonom ((v y) (Sum.inl i)) ((v y) (Sum.inr ())))) =
                emb i (bivarMonom (e (Sum.inl i)) (e (Sum.inr ()))) :=
            hsum_v.trans hv.1
          have hsum_fn :
              (∑ y : T, emb i (bivarMonom ((v y) (Sum.inl i)) ((v y) (Sum.inr ())))) =
                emb i (∑ y : T, bivarMonom ((v y) (Sum.inl i)) ((v y) (Sum.inr ()))) :=
            (map_sum (emb i) _ _).symm
          rw [hsum_fn] at hsum_emb
          exact hemb_inj i hsum_emb
        · intro u hu
          simp only [V, Finset.mem_filter, Finset.mem_finsuppAntidiag, Finset.subset_univ,
            and_true, Finsupp.equivFunOnFinite_symm_apply_apply] at hu ⊢
          refine ⟨?_, fun y ↦ ⟨u y, rfl⟩⟩
          rw [← map_sum, hu]
        · intro v hv
          rw [Finset.mem_filter] at hv
          ext y : 1
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
          obtain ⟨u, hu⟩ := hv.2 y
          rw [hu, hemb_inl, ite_eq_left rfl, hemb_inr]
          congr 1
          ext k; fin_cases k <;> simp
        · intro u _
          ext y : 1
          simp [emb]
        · intro v hv
          rw [Finset.mem_filter] at hv
          refine Finset.prod_congr rfl fun y _ ↦ ?_
          obtain ⟨u, hu⟩ := hv.2 y
          have hu_eq : bivarMonom ((v y) (Sum.inl i)) ((v y) (Sum.inr ())) = u := by
            rw [hu, hemb_inl, ite_eq_left rfl, hemb_inr]
            ext k; fin_cases k <;> simp
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
          rw [hu_eq, hu]
          have hm1 : bivarMonom 1 y.1 ≠ 0 := fun h ↦ by
            have := congrArg (fun w : Fin 2 →₀ ℕ ↦ w 0) h; simp at this
          have hm2 : emb i (bivarMonom 1 y.1) ≠ 0 := fun h ↦ by
            have := congrArg (fun w : Fin t ⊕ Unit →₀ ℕ ↦ w (Sum.inl i)) h
            rw [hemb_inl, ite_eq_left rfl] at this
            simp at this
          rw [coeff_invOfUnit_one_sub_monomial _ hm2, coeff_invOfUnit_one_sub_monomial _ hm1]
          have hiff : (∃ r : ℕ, emb i u = r • emb i (bivarMonom 1 y.1)) ↔
              ∃ r : ℕ, u = r • bivarMonom 1 y.1 := by
            constructor
            · rintro ⟨r, hr⟩
              exact ⟨r, hemb_inj i (hr.trans (map_nsmul (emb i) r _).symm)⟩
            · rintro ⟨r, rfl⟩
              exact ⟨r, map_nsmul (emb i) r _⟩
          rw [if_congr hiff rfl rfl]
      conv_lhs => rw [hform]
      rw [hprod_eval, coeff_finset_prod_inv_one_sub (fun y hy ↦
          hA i y (Finset.mem_filter.mp hy).2),
        ← restrictedPartCount_eq_cut]
    · rw [ite_eq_right hform]
      rw [MvPowerSeries.coeff_prod]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hdsum : ∑ x ∈ S, d x = e := (Finset.mem_finsuppAntidiag.mp hd).1
      have hnex : ∃ x ∈ S, ¬ ∃ r : ℕ, d x = r • emb i (bivarMonom 1 x.1) := by
        by_contra! hall
        apply hform
        have hde : ∀ x ∈ S, ∃ c₁ c₂ : ℕ, d x = emb i (bivarMonom c₁ c₂) := fun x hx ↦ by
          obtain ⟨r, hr⟩ := hall x hx
          exact ⟨r, r * x.1, by rw [hr, ← map_nsmul]; simp⟩
        choose c₁ c₂ hc using hde
        have hsum_emb : e = emb i (bivarMonom (∑ x ∈ S.attach, c₁ x.1 x.2)
            (∑ x ∈ S.attach, c₂ x.1 x.2)) := by
          rw [← hdsum, ← Finset.sum_attach S d]
          have hsum_c : (∑ x ∈ S.attach, d x.1) =
              ∑ x ∈ S.attach, emb i (bivarMonom (c₁ x.1 x.2) (c₂ x.1 x.2)) :=
            Finset.sum_congr rfl fun x _ ↦ hc x.1 x.2
          rw [hsum_c, ← map_sum, bivarMonom_sum]
        have h0 := congrArg (fun w : Fin t ⊕ Unit →₀ ℕ ↦ w (Sum.inl i)) hsum_emb
        have h1 := congrArg (fun w : Fin t ⊕ Unit →₀ ℕ ↦ w (Sum.inr ())) hsum_emb
        rw [hemb_inl, ite_eq_left rfl, bivarMonom_apply_zero] at h0
        rw [hemb_inr, bivarMonom_apply_one] at h1
        rwa [← h0, ← h1] at hsum_emb
      obtain ⟨x₀, hx₀, hnx₀⟩ := hnex
      refine Finset.prod_eq_zero hx₀ ?_
      have hm0 : emb i (bivarMonom 1 x₀.1) ≠ 0 := fun h ↦ by
        have := congrArg (fun w : Fin t ⊕ Unit →₀ ℕ ↦ w (Sum.inl i)) h
        rw [hemb_inl, ite_eq_left rfl] at this
        simp at this
      rw [coeff_invOfUnit_one_sub_monomial _ hm0, ite_eq_right hnx₀]
  have hmb_eq : multiBlockPartGenSeries A = ∏ i : Fin t, blockFactor i := by
    rw [multiBlockPartGenSeries_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    refine tprod_congr fun x ↦ ?_
    rw [hemb_single]
  rw [hmb_eq, MvPowerSeries.coeff_prod]
  let W := (Finset.univ : Finset (Fin t)).finsuppAntidiag (blockMonom ks b)
  have hW_split : ∑ d ∈ W, ∏ i : Fin t, MvPowerSeries.coeff (d i) (blockFactor i) =
      ∑ bs ∈ (Finset.univ : Finset (Fin t)).finsuppAntidiag b,
        ∏ i : Fin t, (restrictedPartCount (A i) (ks i) (bs i) : ℤ) := by
    have hfilt : ∑ d ∈ W, ∏ i : Fin t, MvPowerSeries.coeff (d i) (blockFactor i) =
        ∑ d ∈ W.filter (fun d ↦
            ∀ i : Fin t, d i = emb i (bivarMonom (ks i) ((d i) (Sum.inr ())))),
          ∏ i : Fin t, (restrictedPartCount (A i) (ks i) ((d i) (Sum.inr ())) : ℤ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdsum := (Finset.mem_finsuppAntidiag.mp hd).1
      have hterm : ∀ i : Fin t, MvPowerSeries.coeff (d i) (blockFactor i) =
          if d i = emb i (bivarMonom ((d i) (Sum.inl i)) ((d i) (Sum.inr ()))) then
            (restrictedPartCount (A i) ((d i) (Sum.inl i)) ((d i) (Sum.inr ())) : ℤ)
          else 0 := fun i ↦ hfactor_coeff i (d i)
      by_cases hall : ∀ i : Fin t, d i = emb i (bivarMonom (ks i) ((d i) (Sum.inr ())))
      · rw [ite_eq_left hall]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi0 := congrArg (fun w : Fin t ⊕ Unit →₀ ℕ ↦ w (Sum.inl i)) (hall i)
        rw [hemb_inl, ite_eq_left rfl, bivarMonom_apply_zero] at hi0
        rw [hterm i, hi0, ite_eq_left (hall i)]
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        by_cases hform : d i₀ = emb i₀ (bivarMonom ((d i₀) (Sum.inl i₀)) ((d i₀) (Sum.inr ())))
        · have hdi : ∀ j : Fin t,
              d j = emb j (bivarMonom ((d j) (Sum.inl j)) ((d j) (Sum.inr ()))) →
                (d j) (Sum.inl i₀) = if j = i₀ then (d i₀) (Sum.inl i₀) else 0 := by
            intro j hj
            rw [hj]
            by_cases hji : j = i₀
            · subst hji; simp [emb]
            · rw [hemb_inl, ite_eq_right hji, ite_eq_right hji]
          have hd_zero : (d i₀) (Sum.inl i₀) ≠ ks i₀ :=
            fun heq ↦ hi₀ (by rw [← heq]; exact hform)
          have hother : ∃ j : Fin t, j ≠ i₀ ∧ 0 < (d j) (Sum.inl i₀) := by
            have hsum_ev := congrArg (fun w : Fin t ⊕ Unit →₀ ℕ ↦ w (Sum.inl i₀)) hdsum
            have hsum_fn : (∑ j : Fin t, d j) (Sum.inl i₀) = ∑ j : Fin t, (d j) (Sum.inl i₀) :=
              finset_sum_finsupp_apply Finset.univ d (Sum.inl i₀)
            rw [hsum_fn, blockMonom_apply_inl] at hsum_ev
            by_contra! hle
            have hall0 : ∀ j : Fin t, j ≠ i₀ → (d j) (Sum.inl i₀) = 0 := fun j hj ↦
              Nat.eq_zero_of_le_zero (hle j hj)
            have hsingle := Finset.sum_eq_single i₀ (fun j _ hj ↦ hall0 j hj)
              (fun h ↦ absurd (Finset.mem_univ i₀) h)
            rw [hsingle] at hsum_ev
            exact hd_zero hsum_ev
          obtain ⟨j₀, hj₀, hpos⟩ := hother
          have hnj₀ : ¬ d j₀ = emb j₀ (bivarMonom ((d j₀) (Sum.inl j₀)) ((d j₀) (Sum.inr ()))) :=
            fun hfj₀ ↦ by
            have hval := hdi j₀ hfj₀
            rw [ite_eq_right hj₀] at hval
            omega
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hterm j₀, ite_eq_right hnj₀])
        · exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hterm i₀, ite_eq_right hform])
    rw [hfilt]
    refine Finset.sum_nbij'
      (fun d ↦ Finsupp.equivFunOnFinite.symm (fun i : Fin t ↦ (d i) (Sum.inr ())))
      (fun bs ↦ Finsupp.equivFunOnFinite.symm (fun i : Fin t ↦ emb i (bivarMonom (ks i) (bs i))))
      ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd
      simp only [W, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true,
        Finsupp.equivFunOnFinite_symm_apply_apply] at hd ⊢
      have hsum_inr := congrArg (fun w : Fin t ⊕ Unit →₀ ℕ ↦ w (Sum.inr ())) hd.1
      have hsum_fn : (∑ i : Fin t, d i) (Sum.inr ()) = ∑ i : Fin t, (d i) (Sum.inr ()) :=
        finset_sum_finsupp_apply Finset.univ d (Sum.inr ())
      simpa [hsum_fn] using hsum_inr
    · intro bs hbs
      simp only [W, Finset.mem_filter, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true,
        Finsupp.equivFunOnFinite_symm_apply_apply] at hbs ⊢
      refine ⟨?_, fun i ↦ ?_⟩
      · ext x
        rcases x with j | ⟨⟩
        · have hsum_fn : (∑ i : Fin t, emb i (bivarMonom (ks i) (bs i))) (Sum.inl j) =
              ∑ i : Fin t, (emb i (bivarMonom (ks i) (bs i))) (Sum.inl j) :=
            finset_sum_finsupp_apply Finset.univ _ (Sum.inl j)
          rw [hsum_fn, blockMonom_apply_inl, Finset.sum_eq_single j]
          · rw [hemb_inl, ite_eq_left rfl, bivarMonom_apply_zero]
          · intro i _ hij; rw [hemb_inl, ite_eq_right hij]
          · intro h; exact absurd (Finset.mem_univ j) h
        · have hsum_fn : (∑ i : Fin t, emb i (bivarMonom (ks i) (bs i))) (Sum.inr ()) =
              ∑ i : Fin t, (emb i (bivarMonom (ks i) (bs i))) (Sum.inr ()) :=
            finset_sum_finsupp_apply Finset.univ _ (Sum.inr ())
          rw [hsum_fn, blockMonom_apply_inr]
          simpa [hemb_inr] using hbs
      · simp [emb]
    · intro d hd
      rw [Finset.mem_filter] at hd
      ext i : 1
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      exact (hd.2 i).symm
    · intro bs _
      ext i : 1
      simp [emb]
    · intro d _
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
  rw [hW_split]
  have hcard :
      ∑ bs ∈ (Finset.univ : Finset (Fin t)).finsuppAntidiag b,
          ∏ i : Fin t, restrictedPartCount (A i) (ks i) (bs i) =
        multiBlockPartCount A ks b := by
    let B := {f : Fin t → ℕ // ∑ i : Fin t, f i = b}
    let e_antidiag : ↥((Finset.univ : Finset (Fin t)).finsuppAntidiag b) ≃ B :=
      { toFun := fun bs ↦ ⟨fun i ↦ bs.1 i, (Finset.mem_finsuppAntidiag.mp bs.2).1⟩
        invFun := fun f ↦ ⟨Finsupp.equivFunOnFinite.symm f.1,
          Finset.mem_finsuppAntidiag.mpr ⟨by simpa using f.2, Finset.subset_univ _⟩⟩
        left_inv := fun bs ↦ Subtype.ext <| Finsupp.ext fun i ↦ by simp
        right_inv := fun f ↦ Subtype.ext <| funext fun i ↦ by simp }
    let : Fintype B := Fintype.ofEquiv _ e_antidiag
    let e_part :
        {p : (i : Fin t) → Σ s : ℕ, Nat.Partition s //
          (∀ i, (p i).2.parts.card = ks i ∧ ∀ x ∈ (p i).2.parts, x ∈ A i) ∧ ∑ i, (p i).1 = b} ≃
        Σ bs : B, (i : Fin t) →
          {q : Nat.Partition (bs.1 i) // q.parts.card = ks i ∧ ∀ x ∈ q.parts, x ∈ A i} :=
      { toFun := fun p ↦ ⟨⟨fun i ↦ (p.1 i).1, p.2.2⟩, fun i ↦ ⟨(p.1 i).2, p.2.1 i⟩⟩
        invFun := fun ⟨bs, f⟩ ↦ ⟨fun i ↦ ⟨bs.1 i, (f i).1⟩, fun i ↦ (f i).2, bs.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [multiBlockPartCount_def, Nat.card_congr e_part, Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    have hpi : ∀ bs : B,
        Fintype.card ((i : Fin t) →
          {q : Nat.Partition (bs.1 i) // q.parts.card = ks i ∧ ∀ x ∈ q.parts, x ∈ A i}) =
          ∏ i : Fin t, restrictedPartCount (A i) (ks i) (bs.1 i) := fun bs ↦ by
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Nat.card_eq_fintype_card, restrictedPartCount_def]
    simp_rw [hpi]
    rw [← Finset.sum_coe_sort ((Finset.univ : Finset (Fin t)).finsuppAntidiag b)
      (fun bs ↦ ∏ i : Fin t, restrictedPartCount (A i) (ks i) (bs i))]
    exact Fintype.sum_equiv e_antidiag _ _ fun _ ↦ rfl
  rw [← hcard, Nat.cast_sum]
  simp only [Nat.cast_prod]

end Papers.arxiv_2403_01923
