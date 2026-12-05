module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Golovnev, Zeyu Guo, Pooya Hatami,
   Satyajeet Nagargoje, Chao Yan, "Hilbert Functions and Low-Degree Randomness Extractors",
   arXiv:2405.10277, https://arxiv.org/abs/2405.10277. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2405_10277.MultiOutputExtractors
public import Papers.arxiv_2405_10277.StructuredExtractors
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sharpness Counterexamples and Non-Vacuity Witnesses

Formalizes compiling counterexamples under standard Lean axioms establishing sharpness of the
Section 8 repairs documented in `README.md` (`## Formalization Notes`), together with concrete
non-degenerate joint-hypothesis non-vacuity witnesses for the headline theorems of
`arXiv:2405.10277`.
-/

public section

namespace Papers.arxiv_2405_10277

open Finset
open scoped Cslib.Probability.PMF

section CaseOneCounterexamples

private theorem uniformOfFintype_map_apply_eq {α β : Type*} [Fintype α] [Nonempty α]
    (f : α → β) (y : β) :
    ((Cslib.Probability.PMF.uniformOfFintype α).map f) y =
      (Nat.card {x : α // f x = y} : ENNReal) / (Fintype.card α : ENNReal) := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply,
    show ∀ x : α, (if y = f x then ((Fintype.card α : ENNReal))⁻¹ else 0) =
      if f x = y then ((Fintype.card α : ENNReal))⁻¹ else 0 from fun x => by
        by_cases h : y = f x <;> simp [h, eq_comm]]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype, ENNReal.div_eq_inv_mul, mul_comm]

/-- **Sharpness counterexample for Theorem 8.3(3)–(4) (`thm:extrForSources`) at `d = 1, ℓ = 1`**:
for every `n ≥ 2` and every degree-1 polynomial `p ∈ F2Poly n 1`, there exists a distribution
`X` over `𝔽_2^n` with `H_∞(X) ≥ n - 1` that is simultaneously a degree-1 polynomial source and
a size-`n` `AC[⊕]` circuit source on which `p` is constant, so `Δ(p(X), U_1) = 1/2`.
(In the paper's literal statement for all `ℓ, d ≥ 1`, at `d = 1, ℓ = 1` the negative exponents
`6 / (1 - 2) = -6` and `4 * 2 / (1 - 4) = -8/3` make `k = n - 1` satisfy both entropy bounds
for all sufficiently large `n`, yet no degree-1 extractor exists.) -/
theorem counterexample_extrForSources_small_deg {n : ℕ} (hn : 2 ≤ n) (p : F2Poly n 1) :
    ∃ X : PMF (Fin n → ZMod 2),
      IsDegreeSource n 1 X ∧
      IsACPlusCircuitSource n (n ^ 1) X ∧
      ((n - 1 : ℕ) : ℝ) ≤ Cslib.Probability.PMF.minEntropy X ∧
      dist (X.map fun x => MvPolynomial.eval x p.1)
        (Cslib.Probability.PMF.uniformOfFintype (ZMod 2)) = 1 / 2 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- Express `p` as an affine linear functional `x ↦ (∑ i, a i * x i) + c`.
  let a : Fin (m + 1) → ZMod 2 := fun i => p.1.coeff (Finsupp.single i 1)
  let c : ZMod 2 := p.1.coeff 0
  have hp_aff : ∀ x : Fin (m + 1) → ZMod 2,
      MvPolynomial.eval x p.1 = (∑ i : Fin (m + 1), a i * x i) + c := by
    intro x
    have hdeg := eval_fqPoly_totalDegree_le p
    conv_lhs => rw [p.1.as_sum]
    rw [map_sum]
    have hsupp : p.1.support ⊆ insert (0 : Fin (m + 1) →₀ ℕ)
      (Finset.univ.image fun i : Fin (m + 1) => Finsupp.single i 1) := by
      intro e he
      have hed : e.degree ≤ 1 := le_trans (MvPolynomial.le_totalDegree he) hdeg
      rw [finsupp_degree_eq_sum] at hed
      rcases Nat.eq_zero_or_pos (∑ i : Fin (m + 1), e i) with h0 | h1
      · have he0 : e = 0 := by
          ext i
          have := Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i)
          simpa using this
        rw [he0]
        exact Finset.mem_insert_self _ _
      · have hsum1 : ∑ i : Fin (m + 1), e i = 1 := by omega
        have hex : ∃ i : Fin (m + 1), e i ≠ 0 := by
          by_contra hall; push Not at hall
          have : ∑ i : Fin (m + 1), e i = 0 := Finset.sum_eq_zero fun i _ => hall i
          omega
        obtain ⟨i₀, hi₀⟩ := hex
        have hei₀ : e i₀ = 1 := by
          have hle := Finset.single_le_sum (f := fun i => e i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i₀)
          omega
        have he_eq : e = Finsupp.single i₀ 1 := by
          ext j
          by_cases hj : j = i₀
          · subst hj; simp [hei₀]
          · simp only [Finsupp.single_apply, Ne.symm hj, ↓reduceIte]
            have h2 := Finset.add_sum_erase Finset.univ (fun i => e i) (Finset.mem_univ i₀)
            have hrest : ∑ i ∈ Finset.univ.erase i₀, e i = 0 := by omega
            exact Finset.sum_eq_zero_iff.mp hrest j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, he_eq.symm⟩)
    rw [Finset.sum_subset hsupp (fun e _ he => by
      simp [MvPolynomial.notMem_support_iff.mp he])]
    have h0not : (0 : Fin (m + 1) →₀ ℕ) ∉
        Finset.univ.image (fun i : Fin (m + 1) => Finsupp.single i 1) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      have := congrArg (fun f => f i) hi
      simp at this
    rw [Finset.sum_insert h0not, add_comm]
    congr 1
    · rw [Finset.sum_image (fun i _ j _ hij => by
        by_contra hne
        have := congrArg (fun f => f i) hij
        simp [Finsupp.single_eq_of_ne hne] at this)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [a, MvPolynomial.eval_monomial, Finsupp.prod_single_index]
    · simp [c]
  -- Pick a linear injection `f : 𝔽_2^m → 𝔽_2^{m + 1}` inside `{x | ∑ a_i x_i = 0}`!
  have hconst_dist : ∀ (X : PMF (Fin (m + 1) → ZMod 2)) (b : ZMod 2),
      (∀ x ∈ X.support, MvPolynomial.eval x p.1 = b) →
      dist (X.map fun x => MvPolynomial.eval x p.1)
        (Cslib.Probability.PMF.uniformOfFintype (ZMod 2)) = 1 / 2 := by
    intro X b hb
    rw [dist_uniformOfFintype_zmod2]
    have hmap_pure : X.map (fun x => MvPolynomial.eval x p.1) = PMF.pure b := by
      ext y
      rw [PMF.map_apply, PMF.pure_apply]
      trans ∑' x, (if y = b then X x else 0)
      · refine tsum_congr fun x => ?_
        by_cases hx : x ∈ X.support
        · rw [hb x hx]
          by_cases hy : y = b <;> simp [hy]
        · have h0 : X x = 0 := (PMF.apply_eq_zero_iff X x).mpr hx
          simp [h0]
      · split_ifs
        · exact X.tsum_coe
        · simp
    rw [hmap_pure, PMF.pure_apply]
    have hb2 : b = 0 ∨ b = 1 := by
      fin_cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hb2 with rfl | rfl
    · simp [show (1 : ZMod 2) ≠ 0 by decide]
    · simp; norm_num
  by_cases ha0 : ∀ i : Fin (m + 1), a i = 0
  · -- `p` is constant on all of `𝔽_2^{m + 1}`; take `X = U_{m + 1}`.
    let X := Cslib.Probability.PMF.uniformOfFintype (Fin (m + 1) → ZMod 2)
    refine ⟨X, ?_, ?_, ?_, hconst_dist X c (fun x _ => by simp [hp_aff, ha0])⟩
    · rw [isDegreeSource_iff]
      refine ⟨m + 1, id, ?_, by simp [X, PMF.map_id]⟩
      rw [isDegreeMap_iff]
      intro j
      refine ⟨⟨MvPolynomial.X j, ?_⟩, fun x => by simp⟩
      rw [mem_f2Poly]
      intro e he
      rw [MvPolynomial.support_X, Finset.mem_singleton] at he
      subst he
      rw [mem_boundedExponents]
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i = j
        · subst hi; simp [ZMod.card]
        · simp [Ne.symm hi, ZMod.card]
      · simp
    · rw [isACPlusCircuitSource_iff]
      refine ⟨m + 1, id, ?_, by simp [X, PMF.map_id]⟩
      rw [isACPlusCircuitMap_iff]
      refine ⟨⟨Cslib.Circuits.Program.empty, fun j => .input j⟩, by simp, fun x => ?_⟩
      ext j
      simp [circuit_eval_apply, bitStringEquivF2_apply, bitStringEquivF2_symm_apply]
    · rw [Cslib.Probability.PMF.le_minEntropy_iff]
      intro x
      rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
      exact inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le (m + 1) 1))
  · push Not at ha0
    obtain ⟨i₀, hi₀_ne⟩ := ha0
    have hi₀ : a i₀ = 1 := by
      generalize a i₀ = z at hi₀_ne ⊢
      fin_cases z
      · exact absurd rfl hi₀_ne
      · rfl
    -- Parametrize `{x | ∑ a_i x_i = 0}` by `Fin m → ZMod 2`.
    let e_idx : Fin m ↪ Fin (m + 1) :=
      ⟨i₀.succAbove, Fin.succAbove_right_injective⟩
    let L : AffMap m (m + 1) :=
      (fun i j =>
        if i = i₀ then a (e_idx j)
        else if e_idx j = i then 1 else 0,
       fun _ => 0)
    let f : (Fin m → ZMod 2) → (Fin (m + 1) → ZMod 2) := applyAff L
    have hf_succ : ∀ (u : Fin m → ZMod 2) (j : Fin m), f u (e_idx j) = u j := by
      intro u j
      have hne : e_idx j ≠ i₀ := Fin.succAbove_ne i₀ j
      simp only [f, applyAff_apply, L, hne, ↓reduceIte, add_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        have hneq : e_idx j' ≠ e_idx j := fun h => hj' (e_idx.injective h)
        simp [hneq]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hf_i₀ : ∀ u : Fin m → ZMod 2,
        f u i₀ = ∑ j : Fin m, a (e_idx j) * u j := by
      intro u
      simp [f, applyAff_apply, L]
    have hf_inj : Function.Injective f := by
      intro u₁ u₂ h
      ext j
      rw [← hf_succ u₁ j, ← hf_succ u₂ j, h]
    have hf_eval : ∀ u : Fin m → ZMod 2, MvPolynomial.eval (f u) p.1 = c := by
      intro u
      rw [hp_aff]
      have hsum : ∑ i : Fin (m + 1), a i * f u i = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀, one_mul, hf_i₀]
        have herase : ∑ i ∈ Finset.univ.erase i₀, a i * f u i =
            ∑ j : Fin m, a (e_idx j) * u j := by
          refine (Finset.sum_bij (fun j _ => e_idx j) ?_ ?_ ?_ ?_).symm
          · intro j _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i₀ j, Finset.mem_univ _⟩
          · intro j₁ _ j₂ _ h; exact e_idx.injective h
          · intro i hi
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
            exact ⟨k, Finset.mem_univ _, rfl⟩
          · intro j _; rw [hf_succ u j]
        rw [herase]
        exact CharTwo.add_self_eq_zero _
      rw [hsum, zero_add]
    let X := (Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod 2)).map f
    refine ⟨X, ?_, ?_, ?_, hconst_dist X c (fun x hx => by
      rw [PMF.support_map] at hx
      obtain ⟨u, _, rfl⟩ := hx
      exact hf_eval u)⟩
    · rw [isDegreeSource_iff]
      refine ⟨m, f, ?_, rfl⟩
      have hid : IsDegreeMap 1 (id : (Fin (m + 1) → ZMod 2) → (Fin (m + 1) → ZMod 2)) := by
        rw [isDegreeMap_iff]
        intro j
        refine ⟨⟨MvPolynomial.X j, ?_⟩, fun x => by simp⟩
        rw [mem_f2Poly]
        intro e he
        rw [MvPolynomial.support_X, Finset.mem_singleton] at he
        subst he
        rw [mem_boundedExponents]
        refine ⟨fun i => ?_, by simp⟩
        by_cases hi : i = j
        · subst hi; simp [ZMod.card]
        · simp [Ne.symm hi, ZMod.card]
      exact isDegreeMap_comp_affine hid L
    · rw [isACPlusCircuitSource_iff]
      refine ⟨m, f, ?_, rfl⟩
      rw [isACPlusCircuitMap_iff]
      -- Build a 1-gate `XOR` circuit on `m` inputs!
      let active : List (Fin m) := (List.finRange m).filter fun j => a (e_idx j) = 1
      let prog : Cslib.Circuits.Program ACPlusSignature m 1 :=
        Cslib.Circuits.Program.empty.gate
          ⟨.gate active.length, fun k => .input (active.get k)⟩
      let outs : Fin (m + 1) → Cslib.Circuits.Wire m 1 := fun i =>
        if h : i = i₀ then .gate 0
        else .input (Fin.exists_succAbove_eq h).choose
      refine ⟨⟨prog, outs⟩, by simp [pow_one], fun u => ?_⟩
      ext i
      rw [bitStringEquivF2_apply]
      simp only [circuit_eval_apply]
      by_cases hi : i = i₀
      · subst hi
        simp only [outs, ↓reduceDIte, Cslib.Circuits.Wire.elim_gate]
        change boolEquivZMod2 (prog.eval acPlusInterpretation
          ((bitStringEquivF2 m).symm u) (Fin.last 0)) = f u i
        simp only [prog, Cslib.Circuits.Program.eval_gate_last, Cslib.Circuits.Line.eval,
          acPlusInterpretation_gate]
        rw [hf_i₀]
        -- Parity of `active` equals `∑ j, a (e_idx j) * u j`.
        set xb := (bitStringEquivF2 m).symm u
        have hcomp :
            (Cslib.Circuits.Wire.elim xb
              (Cslib.Circuits.Program.empty.eval acPlusInterpretation xb) ∘
                fun k => Cslib.Circuits.Wire.input (active.get k)) =
              fun k => xb (active.get k) := funext fun _ => rfl
        rw [hcomp]
        have hmod : boolEquivZMod2 (Cslib.Circuits.Boolean.modGate 2 active.length
            (fun k => xb (active.get k))) =
            ∑ k : Fin active.length, boolEquivZMod2 (xb (active.get k)) := by
          have hsum : (∑ k : Fin active.length, boolEquivZMod2 (xb (active.get k))) =
              (((Finset.univ.filter fun k : Fin active.length => xb (active.get k) = true).card :
                ℕ) : ZMod 2) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ => ?_
            cases xb (active.get k) <;> simp [boolEquivZMod2_true, boolEquivZMod2_false]
          rw [hsum, Cslib.Circuits.Boolean.modGate]
          set cnt := (Finset.univ.filter fun k : Fin active.length => xb (active.get k) = true).card
          have hlt : cnt % 2 < 2 := Nat.mod_lt cnt (by decide)
          have hmod_eq : (cnt : ZMod 2) = ((cnt % 2 : ℕ) : ZMod 2) := by
            rw [ZMod.natCast_eq_natCast_iff]; exact (Nat.mod_modEq cnt 2).symm
          rw [hmod_eq]
          interval_cases h : cnt % 2
          · simp [boolEquivZMod2_false]
          · simp [boolEquivZMod2_true]
        rw [hmod]
        have hxb : ∀ j : Fin m, boolEquivZMod2 (xb j) = u j := fun j => by
          dsimp only [xb]
          rw [bitStringEquivF2_symm_apply, Equiv.apply_symm_apply]
        have hnodup : active.Nodup :=
          List.Nodup.filter _ (List.nodup_finRange m)
        have hsum_active :
            ∑ k : Fin active.length, boolEquivZMod2 (xb (active.get k)) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin m => a (e_idx j) = 1), u j := by
          refine Finset.sum_bij (fun k _ => active.get k) ?_ ?_ ?_ ?_
          · intro k _
            have hmem : active.get k ∈ active := List.get_mem active k
            have hcond : decide (a (e_idx (active.get k)) = 1) = true :=
              (List.mem_filter.mp hmem).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true hcond⟩
          · intro k₁ _ k₂ _ h
            exact (List.Nodup.get_inj_iff hnodup).mp h
          · intro j hj
            have hcond : a (e_idx j) = 1 := (Finset.mem_filter.mp hj).2
            have hj_mem : j ∈ active :=
              List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hcond⟩
            obtain ⟨k, hk⟩ := List.mem_iff_get.mp hj_mem
            exact ⟨k, Finset.mem_univ k, hk⟩
          · intro k _
            exact hxb (active.get k)
        rw [hsum_active, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hzj : a (e_idx j) = 0 ∨ a (e_idx j) = 1 := by
          generalize a (e_idx j) = z
          fin_cases z
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hzj with h0 | h1
        · simp [h0]
        · simp [h1]
      · simp only [outs, hi, ↓reduceDIte, Cslib.Circuits.Wire.elim_input,
          bitStringEquivF2_symm_apply, Equiv.apply_symm_apply]
        have hk := (Fin.exists_succAbove_eq hi).choose_spec
        have hidx : e_idx (Fin.exists_succAbove_eq hi).choose = i := hk
        have hval := hf_succ u (Fin.exists_succAbove_eq hi).choose
        rw [hidx] at hval
        exact hval.symm
    · rw [Cslib.Probability.PMF.le_minEntropy_iff]
      intro x
      rw [uniformOfFintype_map_apply_eq, ENNReal.toReal_div,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast]
      have hcard_le1 : Nat.card {u : Fin m → ZMod 2 // f u = x} ≤ 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        rw [Finset.card_le_one]
        intro u₁ hu₁ u₂ hu₂
        exact hf_inj ((Finset.mem_filter.mp hu₁).2.trans (Finset.mem_filter.mp hu₂).2.symm)
      have htot : (Fintype.card (Fin m → ZMod 2) : ℝ) = (2 : ℝ) ^ m := by
        simp [ZMod.card]
      rw [htot, Nat.add_sub_cancel, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div]
      gcongr
      exact_mod_cast hcard_le1

/-- Any subset `T ⊆ 𝔽_2^n` of cardinality at most `d + 1` has full Hilbert dimension `|T|`
at degree `d` (by degree-`≤ |T| - 1` Lagrange indicator polynomials). -/
private theorem hilbertFunc_eq_card_of_card_le_succ {n d : ℕ}
    (T : Finset (Fin n → ZMod 2)) (hT : T.card ≤ d + 1) :
    hilbertFunc (T : Set (Fin n → ZMod 2)) d = T.card := by
  classical
  have htop : evalRestrict (T : Set (Fin n → ZMod 2)) d = ⊤ := by
    rw [eq_top_iff]
    intro g _
    rw [mem_evalRestrict]
    -- For each `a ∈ T`, build a degree-`≤ |T| - 1` indicator polynomial `q_a`.
    have hind : ∀ a ∈ T, ∃ q : MvPolynomial (Fin n) (ZMod 2),
        q.totalDegree ≤ d ∧
        MvPolynomial.eval a q = 1 ∧
        ∀ x ∈ T, x ≠ a → MvPolynomial.eval x q = 0 := by
      intro a ha
      have hdiff : ∀ b ∈ T.erase a, ∃ i : Fin n, a i ≠ b i := by
        intro b hb
        have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
        by_contra hall; push Not at hall
        exact hne (funext hall)
      let q : MvPolynomial (Fin n) (ZMod 2) :=
        ∏ b ∈ T.erase a,
          if hb : b ∈ T.erase a then
            MvPolynomial.X (hdiff b hb).choose - MvPolynomial.C (b (hdiff b hb).choose)
          else 1
      refine ⟨q, ?_, ?_, ?_⟩
      · have hprod_deg : ∀ (U : Finset (Fin n → ZMod 2))
            (g : (Fin n → ZMod 2) → MvPolynomial (Fin n) (ZMod 2)),
            (∏ b ∈ U, g b).totalDegree ≤ ∑ b ∈ U, (g b).totalDegree := by
          intro U g
          induction U using Finset.induction_on with
          | empty => simp
          | @insert b U hb ih =>
            rw [Finset.prod_insert hb, Finset.sum_insert hb]
            exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)
        have hdeg : q.totalDegree ≤ ∑ b ∈ T.erase a,
            (if hb : b ∈ T.erase a then
              MvPolynomial.X (hdiff b hb).choose - MvPolynomial.C (b (hdiff b hb).choose)
            else (1 : MvPolynomial (Fin n) (ZMod 2))).totalDegree :=
          hprod_deg _ _
        have hle1 : ∀ b ∈ T.erase a,
            (if hb : b ∈ T.erase a then
              MvPolynomial.X (hdiff b hb).choose - MvPolynomial.C (b (hdiff b hb).choose)
            else (1 : MvPolynomial (Fin n) (ZMod 2))).totalDegree ≤ 1 := by
          intro b hb
          simp only [hb, ↓reduceDIte]
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
          · exact le_of_eq (MvPolynomial.totalDegree_X _)
          · simp
        calc q.totalDegree
            ≤ ∑ _b ∈ T.erase a, 1 := hdeg.trans (Finset.sum_le_sum hle1)
          _ = (T.erase a).card := by simp
          _ = T.card - 1 := Finset.card_erase_of_mem ha
          _ ≤ d := by omega
      · simp only [q, map_prod]
        refine Finset.prod_eq_one fun b hb => ?_
        simp only [hb, ↓reduceDIte, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
        have hne := (hdiff b hb).choose_spec
        generalize a (hdiff b hb).choose = u at hne ⊢
        generalize b (hdiff b hb).choose = v at hne ⊢
        fin_cases u <;> fin_cases v <;> first | exact absurd rfl hne | decide
      · intro x hxT hxa
        simp only [q, map_prod]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hxa, hxT⟩) ?_
        have hxm : x ∈ T.erase a := Finset.mem_erase.mpr ⟨hxa, hxT⟩
        simp [hxm]
    choose q hq_deg hq_one hq_zero using hind
    refine ⟨∑ a ∈ T.attach, MvPolynomial.C (g ⟨a.1, a.2⟩) * q a.1 a.2, ?_, ?_⟩
    · have hsum_deg : ∀ (U : Finset {x // x ∈ T})
          (f : {x // x ∈ T} → MvPolynomial (Fin n) (ZMod 2)),
          (∀ u ∈ U, (f u).totalDegree ≤ d) → (∑ u ∈ U, f u).totalDegree ≤ d := by
        intro U f hf
        induction U using Finset.induction_on with
        | empty => simp
        | @insert u U hu ih =>
          rw [Finset.sum_insert hu]
          exact (MvPolynomial.totalDegree_add _ _).trans
            (max_le (hf u (Finset.mem_insert_self _ _))
              (ih fun v hv => hf v (Finset.mem_insert_of_mem hv)))
      refine hsum_deg _ _ fun a _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simpa using hq_deg a.1 a.2
    · ext ⟨x, hx⟩
      rw [restrictEvalLinearMap_apply, map_sum, Finset.sum_eq_single ⟨x, hx⟩]
      · simp only [map_mul, MvPolynomial.eval_C, hq_one x hx, mul_one]
      · intro a _ hne
        have hxa : x ≠ a.1 := fun h => hne (Subtype.ext h.symm)
        simp only [map_mul, MvPolynomial.eval_C, hq_zero a.1 a.2 x hx hxa, mul_zero]
      · intro h; exact absurd (Finset.mem_attach T ⟨x, hx⟩) h
  rw [hilbertFunc_eq_finrank, htop, finrank_top, Module.finrank_pi_fintype, Module.finrank_self,
    Finset.sum_const, smul_eq_mul, mul_one]
  refine Finset.card_bij (fun x _ => x.1) (fun x _ => Finset.mem_coe.mp x.2)
    (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, Finset.mem_coe.mpr hx⟩, Finset.mem_univ _,
      rfl⟩)

/-- Elementary quartic-vs-L1 inequality: `48 u² - u⁴ ≤ 128 |u|` for all `u : ℝ`. -/
private theorem quartic_le_abs (u : ℝ) : 48 * u ^ 2 - u ^ 4 ≤ 128 * |u| := by
  have h1 : 0 ≤ |u| * (|u| - 4) ^ 2 * (|u| + 8) := by positivity
  have h2 : |u| ^ 2 = u ^ 2 := sq_abs u
  have h4 : |u| ^ 4 = u ^ 4 := by
    calc |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
      _ = (u ^ 2) ^ 2 := by rw [h2]
      _ = u ^ 4 := by ring
  nlinarith

/-- For any `S ⊆ 𝔽_2^n` of size `≤ 4` and any target `y : Fin t → ZMod 2`, the fraction of tuples
`ps : Fin t → F2Poly n 8` mapping every `x ∈ S` to `y` equals `(2^{-t})^{|S|}`. -/
private theorem avg_indicator_prod_eq {n t : ℕ} (S : Finset (Fin n → ZMod 2)) (hS : S.card ≤ 4)
    (y : Fin t → ZMod 2) :
    (∑ ps : Fin t → F2Poly n 8,
        ∏ x ∈ S, (if (fun j => MvPolynomial.eval x (ps j).1) = y then (1 : ℝ) else 0)) /
      (Fintype.card (Fin t → F2Poly n 8) : ℝ) =
      (((2 : ℝ) ^ t)⁻¹) ^ S.card := by
  classical
  have hfull : hilbertFunc (S : Set (Fin n → ZMod 2)) 8 = S.card :=
    hilbertFunc_eq_card_of_card_le_succ S (by omega)
  -- Number of single polynomials `p ∈ F2Poly n 8` agreeing with constant `b` on `S`.
  have hsingle : ∀ b : ZMod 2,
      ((Finset.univ.filter fun p : F2Poly n 8 => ∀ x ∈ S, MvPolynomial.eval x p.1 = b).card : ℝ) *
        (2 : ℝ) ^ S.card = (Fintype.card (F2Poly n 8) : ℝ) := by
    intro b
    have hunif := uniform_eval_restrict_of_hilbertFunc_eq_card (d := 8) S hfull
    have happ := congrArg (fun μ => (μ (fun _ : S => b)).toReal) hunif
    rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.uniformOfFintype_apply] at happ
    simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply,
      eq_comm (a := (fun _ : S => b))] at happ
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_inv, ENNReal.toReal_natCast] at happ
    have hcard_f : Fintype.card (S → ZMod 2) = 2 ^ S.card := by
      simp [ZMod.card]
    have hfib : (Finset.univ.filter fun p : F2Poly n 8 =>
          (fun x : S => MvPolynomial.eval x.1 p.1) = fun _ => b).card =
        (Finset.univ.filter fun p : F2Poly n 8 => ∀ x ∈ S, MvPolynomial.eval x p.1 = b).card := by
      congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Subtype.forall]
    rw [hfib, hcard_f, Nat.cast_pow, Nat.cast_ofNat] at happ
    have hPpos : (0 : ℝ) < Fintype.card (F2Poly n 8) := Nat.cast_pos.mpr Fintype.card_pos
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ S.card := by positivity
    field_simp [hPpos.ne', h2pos.ne'] at happ
    linarith
  -- Product over coordinates `j : Fin t`.
  have hsum_eq :
      (∑ ps : Fin t → F2Poly n 8,
        ∏ x ∈ S, (if (fun j => MvPolynomial.eval x (ps j).1) = y then (1 : ℝ) else 0)) =
      ((Fintype.piFinset fun j : Fin t =>
        Finset.univ.filter fun p : F2Poly n 8 => ∀ x ∈ S, MvPolynomial.eval x p.1 = y j).card :
        ℝ) := by
    have hterm : ∀ ps : Fin t → F2Poly n 8,
        (∏ x ∈ S, (if (fun j => MvPolynomial.eval x (ps j).1) = y then (1 : ℝ) else 0)) =
        if ps ∈ Fintype.piFinset (fun j : Fin t =>
          Finset.univ.filter fun p : F2Poly n 8 => ∀ x ∈ S, MvPolynomial.eval x p.1 = y j) then 1
        else 0 := by
      intro ps
      by_cases h : ∀ x ∈ S, (fun j => MvPolynomial.eval x (ps j).1) = y
      · have hmem : ps ∈ Fintype.piFinset (fun j : Fin t =>
            Finset.univ.filter fun p : F2Poly n 8 => ∀ x ∈ S, MvPolynomial.eval x p.1 = y j) := by
          rw [Fintype.mem_piFinset]
          intro j
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => congrFun (h x hx) j⟩
        simp only [hmem, ↓reduceIte]
        exact Finset.prod_eq_one fun x hx => by simp [h x hx]
      · have hnot : ps ∉ Fintype.piFinset (fun j : Fin t =>
            Finset.univ.filter fun p : F2Poly n 8 => ∀ x ∈ S, MvPolynomial.eval x p.1 = y j) := by
          intro hmem
          apply h
          intro x hx
          ext j
          exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hmem j)).2 x hx
        simp only [hnot, ↓reduceIte]
        push Not at h
        obtain ⟨x, hx, hne⟩ := h
        exact Finset.prod_eq_zero hx (by simp [hne])
    simp_rw [hterm]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum_eq, Fintype.card_piFinset, Fintype.card_pi_const, Nat.cast_prod, Nat.cast_pow]
  have hPpos : (0 : ℝ) < Fintype.card (F2Poly n 8) := Nat.cast_pos.mpr Fintype.card_pos
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ S.card := by positivity
  have hdiv_prod :
      (∏ j : Fin t, ((Finset.univ.filter fun p : F2Poly n 8 =>
          ∀ x ∈ S, MvPolynomial.eval x p.1 = y j).card : ℝ)) /
        (Fintype.card (F2Poly n 8) : ℝ) ^ t =
      ∏ j : Fin t, (((Finset.univ.filter fun p : F2Poly n 8 =>
          ∀ x ∈ S, MvPolynomial.eval x p.1 = y j).card : ℝ) /
        (Fintype.card (F2Poly n 8) : ℝ)) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hdiv_prod]
  have heach : ∀ j : Fin t,
      ((Finset.univ.filter fun p : F2Poly n 8 =>
        ∀ x ∈ S, MvPolynomial.eval x p.1 = y j).card : ℝ) / (Fintype.card (F2Poly n 8) : ℝ) =
      ((2 : ℝ) ^ S.card)⁻¹ := by
    intro j
    rw [div_eq_iff hPpos.ne']
    have h1 := hsingle (y j)
    have h2 : ((2 : ℝ) ^ S.card)⁻¹ * (Fintype.card (F2Poly n 8) : ℝ) =
        ((Finset.univ.filter fun p : F2Poly n 8 =>
          ∀ x ∈ S, MvPolynomial.eval x p.1 = y j).card : ℝ) := by
      rw [← h1]; field_simp [h2pos.ne']
    exact h2.symm
  simp_rw [heach]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow, ← inv_pow, ← pow_mul,
    ← pow_mul, mul_comm]

/-- Second/fourth-moment fiber anticoncentration bound: for `t = n - 1` and `n ≥ 2^40`, every
target `y ∈ 𝔽_2^t` satisfies `E_{ps}[|N_y - 2|] ≥ 29 / 64` for `t` independent uniform
degree-`≤ 8` polynomials. -/
private theorem avg_fiber_abs_sub_two_ge {n t : ℕ} (ht : t = n - 1) (hn : 2 ^ 40 ≤ n)
    (y : Fin t → ZMod 2) :
    (29 / 64 : ℝ) ≤
      (∑ ps : Fin t → F2Poly n 8,
        |((Finset.univ.filter fun x : Fin n → ZMod 2 =>
            (fun j => MvPolynomial.eval x (ps j).1) = y).card : ℝ) - 2|) /
      (Fintype.card (Fin t → F2Poly n 8) : ℝ) := by
  classical
  let P_all : ℝ := (Fintype.card (Fin t → F2Poly n 8) : ℝ)
  have hP_pos : 0 < P_all := Nat.cast_pos.mpr Fintype.card_pos
  let q : ℝ := ((2 : ℝ) ^ t)⁻¹
  have hq_pos : 0 < q := by positivity
  have hq_le : q ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ t := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [one_div]
    exact inv_anti₀ (by norm_num) h4
  have hMq : (2 : ℝ) ^ n * q = 2 := by
    have hn_eq : n = t + 1 := by omega
    conv_lhs => rw [hn_eq, pow_succ]
    dsimp only [q]
    field_simp
  let I (ps : Fin t → F2Poly n 8) (x : Fin n → ZMod 2) : ℝ :=
    if (fun j => MvPolynomial.eval x (ps j).1) = y then 1 else 0
  let Z (ps : Fin t → F2Poly n 8) (x : Fin n → ZMod 2) : ℝ := I ps x - q
  have hNy_eq : ∀ ps : Fin t → F2Poly n 8,
      ((Finset.univ.filter fun x : Fin n → ZMod 2 =>
          (fun j => MvPolynomial.eval x (ps j).1) = y).card : ℝ) - 2 =
        ∑ x : Fin n → ZMod 2, Z ps x := by
    intro ps
    have hcard : ((Finset.univ.filter fun x : Fin n → ZMod 2 =>
          (fun j => MvPolynomial.eval x (ps j).1) = y).card : ℝ) =
        ∑ x : Fin n → ZMod 2, I ps x := by
      simp [I, Finset.sum_boole]
    rw [hcard, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, hMq]
  -- Helper: average of `∏_{x ∈ S} I ps x` is `q ^ S.card` when `S.card ≤ 4`.
  have hI_avg : ∀ (S : Finset (Fin n → ZMod 2)), S.card ≤ 4 →
      (∑ ps : Fin t → F2Poly n 8, ∏ x ∈ S, I ps x) / P_all = q ^ S.card := fun S hS =>
    avg_indicator_prod_eq S hS y
  have hZ_pow : ∀ (x : Fin n → ZMod 2) (m : ℕ), 1 ≤ m →
      ∀ ps, (I ps x) ^ m = I ps x := fun x m hm ps => by
    dsimp only [I]; split_ifs <;> simp [zero_pow (by omega : m ≠ 0)]
  have hZ2_same : ∀ x : Fin n → ZMod 2, (∑ ps, Z ps x * Z ps x) / P_all = q * (1 - q) := by
    intro x
    have h1 := hI_avg {x} (by simp)
    simp only [Finset.prod_singleton, Finset.card_singleton, pow_one] at h1
    have hpt : ∀ ps, Z ps x * Z ps x = (1 - 2 * q) * I ps x + q ^ 2 := fun ps => by
      have hsq : I ps x * I ps x = I ps x := by simpa [sq] using hZ_pow x 2 (by decide) ps
      dsimp only [Z]; linarith [hsq]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [add_div, mul_div_assoc, h1, show (Fintype.card (Fin t → F2Poly n 8) : ℝ) * q ^ 2 / P_all =
      q ^ 2 by exact mul_div_cancel_left₀ _ hP_pos.ne']
    ring
  have hZ2_ne : ∀ {x₁ x₂ : Fin n → ZMod 2}, x₁ ≠ x₂ →
      (∑ ps, Z ps x₁ * Z ps x₂) / P_all = 0 := by
    intro x₁ x₂ hne
    have h12 := hI_avg {x₁, x₂} (by rw [Finset.card_pair hne]; decide)
    simp_rw [Finset.prod_pair hne] at h12
    rw [Finset.card_pair hne] at h12
    have h1 := hI_avg {x₁} (by simp)
    have h2 := hI_avg {x₂} (by simp)
    simp only [Finset.prod_singleton, Finset.card_singleton, pow_one] at h1 h2
    have hpt : ∀ ps, Z ps x₁ * Z ps x₂ = I ps x₁ * I ps x₂ - q * I ps x₁ - q * I ps x₂ + q ^ 2 :=
      fun ps => by dsimp only [Z]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [add_div, sub_div, sub_div, mul_div_assoc, mul_div_assoc, h12, h1, h2,
      mul_div_cancel_left₀ _ hP_pos.ne']
    ring
  -- Second moment: `E[(∑ Z_x)²] = 2 (1 - q) ≥ 3/2`.
  have hM2 : (3 / 2 : ℝ) ≤ (∑ ps, (∑ x : Fin n → ZMod 2, Z ps x) ^ 2) / P_all := by
    have hexp : ∑ ps, (∑ x : Fin n → ZMod 2, Z ps x) ^ 2 =
        ∑ x₁ : Fin n → ZMod 2, ∑ x₂ : Fin n → ZMod 2, ∑ ps, Z ps x₁ * Z ps x₂ := by
      simp_rw [sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
    rw [hexp, Finset.sum_div]
    have hinner : ∀ x₁ : Fin n → ZMod 2,
        (∑ x₂ : Fin n → ZMod 2, ∑ ps, Z ps x₁ * Z ps x₂) / P_all = q * (1 - q) := by
      intro x₁
      rw [Finset.sum_div, Finset.sum_eq_single x₁]
      · exact hZ2_same x₁
      · intro x₂ _ hne; exact hZ2_ne hne.symm
      · intro h; exact absurd (Finset.mem_univ x₁) h
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, hMq]
    linarith
  -- Fourth-moment correlation lemmas (all via `hI_avg` on `|S| ≤ 4`!).
  have hZ4_all_eq : ∀ x, (∑ ps, Z ps x ^ 4) / P_all ≤ q := by
    intro x
    have h1 := hI_avg {x} (by simp)
    simp only [Finset.prod_singleton, Finset.card_singleton, pow_one] at h1
    have hpt : ∀ ps, Z ps x ^ 4 = ((1 - q) ^ 4 - q ^ 4) * I ps x + q ^ 4 := fun ps => by
      dsimp only [Z, I]; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [add_div, mul_div_assoc, h1, mul_div_cancel_left₀ _ hP_pos.ne']
    have hq1 : 0 ≤ 1 - q := by linarith
    have hpoly : ((1 - q) ^ 4 - q ^ 4) * q + q ^ 4 = q * (1 - q) * (1 - 3 * q + 3 * q ^ 2) := by
      ring
    rw [hpoly]
    have h3 : 1 - 3 * q + 3 * q ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hZ4_pair : ∀ {x₁ x₂ : Fin n → ZMod 2}, x₁ ≠ x₂ →
      (∑ ps, Z ps x₁ ^ 2 * Z ps x₂ ^ 2) / P_all = q ^ 2 * (1 - q) ^ 2 := by
    intro x₁ x₂ hne
    have h12 := hI_avg {x₁, x₂} (by rw [Finset.card_pair hne]; decide)
    simp_rw [Finset.prod_pair hne] at h12
    rw [Finset.card_pair hne] at h12
    have h1 := hI_avg {x₁} (by simp)
    have h2 := hI_avg {x₂} (by simp)
    simp only [Finset.prod_singleton, Finset.card_singleton, pow_one] at h1 h2
    have hpt : ∀ ps, Z ps x₁ ^ 2 * Z ps x₂ ^ 2 =
        (1 - 2 * q) ^ 2 * (I ps x₁ * I ps x₂) + (1 - 2 * q) * q ^ 2 * I ps x₁ +
          (1 - 2 * q) * q ^ 2 * I ps x₂ + q ^ 4 := fun ps => by
      dsimp only [Z, I]; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [add_div, add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc, h12, h1, h2,
      mul_div_cancel_left₀ _ hP_pos.ne']
    ring
  have hZ_indep_prod : ∀ (x : Fin n → ZMod 2) (A : Finset (Fin n → ZMod 2)),
      x ∉ A → A.card ≤ 3 → (∑ ps, Z ps x * ∏ u ∈ A, I ps u) / P_all = 0 := by
    intro x A hxA hA3
    have h1 := hI_avg (insert x A) (by rw [Finset.card_insert_of_notMem hxA]; omega)
    simp_rw [Finset.prod_insert hxA] at h1
    rw [Finset.card_insert_of_notMem hxA, pow_succ'] at h1
    have h2 := hI_avg A (by omega)
    have hpt : ∀ ps, Z ps x * ∏ u ∈ A, I ps u =
        I ps x * (∏ u ∈ A, I ps u) - q * (∏ u ∈ A, I ps u) := fun ps => by
      dsimp only [Z]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sub_div, mul_div_assoc, h1, h2, sub_self]
  have hZ4_solo : ∀ {a b c d : Fin n → ZMod 2}, a ≠ b → a ≠ c → a ≠ d →
      (∑ ps, Z ps a * Z ps b * Z ps c * Z ps d) / P_all = 0 := by
    intro a b c d hab hac had
    have hI2 : ∀ (u v : Fin n → ZMod 2) ps,
        I ps u * I ps v = ∏ w ∈ ({u, v} : Finset _), I ps w := fun u v ps => by
      by_cases h : u = v
      · subst h; simp only [Finset.pair_eq_singleton, Finset.prod_singleton]
        simpa [sq] using hZ_pow u 2 (by decide) ps
      · rw [Finset.prod_pair h]
    have hI3 : ∀ (u v w : Fin n → ZMod 2) ps,
        I ps u * I ps v * I ps w = ∏ z ∈ ({u, v, w} : Finset _), I ps z := fun u v w ps => by
      rw [hI2 u v ps]
      by_cases h1 : w = u
      · subst h1
        have hmem : w ∈ ({w, v} : Finset _) := Finset.mem_insert_self _ _
        have hset : ({w, v, w} : Finset _) = {w, v} := by ext z; simp [or_comm]
        rw [hset, ← Finset.mul_prod_erase _ _ hmem, mul_comm (I ps w * _), ← mul_assoc]
        have hsq : I ps w * I ps w = I ps w := by simpa [sq] using hZ_pow w 2 (by decide) ps
        rw [hsq]
      · by_cases h2 : w = v
        · subst h2
          have hmem : w ∈ ({u, w} : Finset _) :=
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hset : ({u, w, w} : Finset _) = {u, w} := by ext z; simp
          rw [hset, ← Finset.mul_prod_erase _ _ hmem, mul_comm (I ps w * _), ← mul_assoc]
          have hsq : I ps w * I ps w = I ps w := by simpa [sq] using hZ_pow w 2 (by decide) ps
          rw [hsq]
        · have hnot : w ∉ ({u, v} : Finset _) := by simp [h1, h2]
          have hset : ({u, v, w} : Finset _) = insert w {u, v} := by
            ext z; simp [or_comm, or_left_comm]
          rw [hset, Finset.prod_insert hnot, mul_comm]
    have hexp : ∀ ps, Z ps a * Z ps b * Z ps c * Z ps d =
        Z ps a * (∏ z ∈ ({b, c, d} : Finset _), I ps z)
        - q * (Z ps a * (∏ z ∈ ({b, c} : Finset _), I ps z))
        - q * (Z ps a * (∏ z ∈ ({b, d} : Finset _), I ps z))
        - q * (Z ps a * (∏ z ∈ ({c, d} : Finset _), I ps z))
        + q ^ 2 * (Z ps a * (∏ z ∈ ({b} : Finset _), I ps z))
        + q ^ 2 * (Z ps a * (∏ z ∈ ({c} : Finset _), I ps z))
        + q ^ 2 * (Z ps a * (∏ z ∈ ({d} : Finset _), I ps z))
        - q ^ 3 * (Z ps a * (∏ z ∈ (∅ : Finset _), I ps z)) := fun ps => by
      rw [← hI3 b c d ps, ← hI2 b c ps, ← hI2 b d ps, ← hI2 c d ps]
      simp only [Finset.prod_singleton, Finset.prod_empty, mul_one]
      dsimp only [Z]; ring
    have hcard3 : ({b, c, d} : Finset (Fin n → ZMod 2)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (by simp)))
    have hcard2 : ∀ u v : Fin n → ZMod 2, ({u, v} : Finset (Fin n → ZMod 2)).card ≤ 3 :=
      fun u v => (Finset.card_insert_le _ _).trans (by simp)
    simp_rw [hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      add_div, sub_div, mul_div_assoc]
    rw [hZ_indep_prod a {b, c, d} (by simp [hab, hac, had]) hcard3,
      hZ_indep_prod a {b, c} (by simp [hab, hac]) (hcard2 b c),
      hZ_indep_prod a {b, d} (by simp [hab, had]) (hcard2 b d),
      hZ_indep_prod a {c, d} (by simp [hac, had]) (hcard2 c d),
      hZ_indep_prod a {b} (by simp [hab]) (by simp),
      hZ_indep_prod a {c} (by simp [hac]) (by simp),
      hZ_indep_prod a {d} (by simp [had]) (by simp),
      hZ_indep_prod a ∅ (by simp) (by simp)]
    ring
  -- Fourth moment bound: `E[(∑ Z_x)⁴] ≤ 14`.
  have hM4 : (∑ ps, (∑ x : Fin n → ZMod 2, Z ps x) ^ 4) / P_all ≤ 14 := by
    have hexp : ∑ ps, (∑ x : Fin n → ZMod 2, Z ps x) ^ 4 =
        ∑ a : Fin n → ZMod 2, ∑ b : Fin n → ZMod 2, ∑ c : Fin n → ZMod 2, ∑ d : Fin n → ZMod 2,
          ∑ ps, Z ps a * Z ps b * Z ps c * Z ps d := by
      have h4 : ∀ ps, (∑ x : Fin n → ZMod 2, Z ps x) ^ 4 =
          ∑ a, ∑ b, ∑ c, ∑ d, Z ps a * Z ps b * Z ps c * Z ps d := fun ps => by
        rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq, Finset.sum_mul_sum, Finset.sum_mul_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [h4]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
    have hdiv4 :
        (∑ a : Fin n → ZMod 2, ∑ b : Fin n → ZMod 2, ∑ c : Fin n → ZMod 2,
          ∑ d : Fin n → ZMod 2, ∑ ps, Z ps a * Z ps b * Z ps c * Z ps d) / P_all =
        ∑ a : Fin n → ZMod 2, ∑ b : Fin n → ZMod 2, ∑ c : Fin n → ZMod 2,
          ∑ d : Fin n → ZMod 2, (∑ ps, Z ps a * Z ps b * Z ps c * Z ps d) / P_all := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_div _ _ _
    rw [hexp, hdiv4]
    have hterm_le : ∀ a b c d : Fin n → ZMod 2,
        (∑ ps, Z ps a * Z ps b * Z ps c * Z ps d) / P_all ≤
          (if a = b ∧ a = c ∧ a = d then q else 0) +
          (if a = b ∧ c = d ∧ a ≠ c then q ^ 2 else 0) +
          (if a = c ∧ b = d ∧ a ≠ b then q ^ 2 else 0) +
          (if a = d ∧ b = c ∧ a ≠ b then q ^ 2 else 0) := by
      intro a b c d
      by_cases hab : a = b
      · subst hab
        by_cases hac : a = c
        · subst hac
          by_cases had : a = d
          · subst had
            have hrhs : (if a = a ∧ a = a ∧ a = a then q else 0) +
                (if a = a ∧ a = a ∧ a ≠ a then q ^ 2 else 0) +
                (if a = a ∧ a = a ∧ a ≠ a then q ^ 2 else 0) +
                (if a = a ∧ a = a ∧ a ≠ a then q ^ 2 else 0) = q := by simp
            rw [hrhs]
            have h1 : ∀ ps, Z ps a * Z ps a * Z ps a * Z ps a = Z ps a ^ 4 := fun _ => by ring
            simp_rw [h1]
            exact hZ4_all_eq a
          · have h0 : (∑ ps, Z ps a * Z ps a * Z ps a * Z ps d) / P_all = 0 := by
              have hsw : ∀ ps, Z ps a * Z ps a * Z ps a * Z ps d =
                  Z ps d * Z ps a * Z ps a * Z ps a := fun _ => by ring
              simp_rw [hsw]
              exact hZ4_solo (Ne.symm had) (Ne.symm had) (Ne.symm had)
            rw [h0]
            have : 0 ≤ q := hq_pos.le
            split_ifs <;> positivity
        · by_cases hcd : c = d
          · subst hcd
            have hrhs : (if a = a ∧ a = c ∧ a = c then q else 0) +
                (if a = a ∧ c = c ∧ a ≠ c then q ^ 2 else 0) +
                (if a = c ∧ a = c ∧ a ≠ a then q ^ 2 else 0) +
                (if a = c ∧ a = c ∧ a ≠ a then q ^ 2 else 0) = q ^ 2 := by simp [hac]
            rw [hrhs]
            have hsw : ∀ ps, Z ps a * Z ps a * Z ps c * Z ps c = Z ps a ^ 2 * Z ps c ^ 2 :=
              fun _ => by ring
            simp_rw [hsw, hZ4_pair hac]
            have hle1 : (1 - q) ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg q]
          · have h0 : (∑ ps, Z ps a * Z ps a * Z ps c * Z ps d) / P_all = 0 := by
              have hsw : ∀ ps, Z ps a * Z ps a * Z ps c * Z ps d =
                  Z ps c * Z ps a * Z ps a * Z ps d := fun _ => by ring
              simp_rw [hsw]
              exact hZ4_solo (Ne.symm hac) (Ne.symm hac) hcd
            rw [h0]
            have : 0 ≤ q := hq_pos.le
            split_ifs <;> positivity
      · by_cases hac : a = c
        · subst hac
          by_cases hbd : b = d
          · subst hbd
            have hrhs : (if a = b ∧ a = a ∧ a = b then q else 0) +
                (if a = b ∧ a = b ∧ a ≠ a then q ^ 2 else 0) +
                (if a = a ∧ b = b ∧ a ≠ b then q ^ 2 else 0) +
                (if a = b ∧ b = a ∧ a ≠ b then q ^ 2 else 0) = q ^ 2 := by simp [hab]
            rw [hrhs]
            have hsw : ∀ ps, Z ps a * Z ps b * Z ps a * Z ps b = Z ps a ^ 2 * Z ps b ^ 2 :=
              fun _ => by ring
            simp_rw [hsw, hZ4_pair hab]
            have hle1 : (1 - q) ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg q]
          · have h0 : (∑ ps, Z ps a * Z ps b * Z ps a * Z ps d) / P_all = 0 := by
              have hsw : ∀ ps, Z ps a * Z ps b * Z ps a * Z ps d =
                  Z ps b * Z ps a * Z ps a * Z ps d := fun _ => by ring
              simp_rw [hsw]
              exact hZ4_solo (Ne.symm hab) (Ne.symm hab) hbd
            rw [h0]
            have : 0 ≤ q := hq_pos.le
            split_ifs <;> positivity
        · by_cases had : a = d
          · subst had
            by_cases hbc : b = c
            · subst hbc
              have hrhs : (if a = b ∧ a = b ∧ a = a then q else 0) +
                  (if a = b ∧ b = a ∧ a ≠ b then q ^ 2 else 0) +
                  (if a = b ∧ b = a ∧ a ≠ b then q ^ 2 else 0) +
                  (if a = a ∧ b = b ∧ a ≠ b then q ^ 2 else 0) = q ^ 2 := by simp [hab]
              rw [hrhs]
              have hsw : ∀ ps, Z ps a * Z ps b * Z ps b * Z ps a = Z ps a ^ 2 * Z ps b ^ 2 :=
                fun _ => by ring
              simp_rw [hsw, hZ4_pair hab]
              have hle1 : (1 - q) ^ 2 ≤ 1 := by nlinarith
              nlinarith [sq_nonneg q]
            · have h0 : (∑ ps, Z ps a * Z ps b * Z ps c * Z ps a) / P_all = 0 := by
                have hsw : ∀ ps, Z ps a * Z ps b * Z ps c * Z ps a =
                    Z ps b * Z ps a * Z ps c * Z ps a := fun _ => by ring
                simp_rw [hsw]
                exact hZ4_solo (Ne.symm hab) hbc (Ne.symm hab)
              rw [h0]
              have : 0 ≤ q := hq_pos.le
              split_ifs <;> positivity
          · rw [hZ4_solo hab hac had]
            have : 0 ≤ q := hq_pos.le
            split_ifs <;> positivity
    have hbound_sum :
        (∑ a : Fin n → ZMod 2, ∑ b : Fin n → ZMod 2, ∑ c : Fin n → ZMod 2, ∑ d : Fin n → ZMod 2,
          ((if a = b ∧ a = c ∧ a = d then q else 0) +
           (if a = b ∧ c = d ∧ a ≠ c then q ^ 2 else 0) +
           (if a = c ∧ b = d ∧ a ≠ b then q ^ 2 else 0) +
           (if a = d ∧ b = c ∧ a ≠ b then q ^ 2 else 0))) ≤ 14 := by
      have hS1 : (∑ a : Fin n → ZMod 2, ∑ b, ∑ c, ∑ d,
          if a = b ∧ a = c ∧ a = d then q else 0) = (2 : ℝ) ^ n * q := by
        have heach : ∀ a : Fin n → ZMod 2,
            (∑ b : Fin n → ZMod 2, ∑ c, ∑ d, if a = b ∧ a = c ∧ a = d then q else 0) = q := by
          intro a
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single a]
              · simp
              · intro d _ h; simp [Ne.symm h]
              · intro h; exact absurd (Finset.mem_univ a) h
            · intro c _ h; refine Finset.sum_eq_zero fun d _ => by simp [Ne.symm h]
            · intro h; exact absurd (Finset.mem_univ a) h
          · intro b _ h
            refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by simp [Ne.symm h]
          · intro h; exact absurd (Finset.mem_univ a) h
        simp_rw [heach]
        simp [ZMod.card]
      have hS2 : (∑ a : Fin n → ZMod 2, ∑ b, ∑ c, ∑ d,
          if a = b ∧ c = d ∧ a ≠ c then q ^ 2 else 0) ≤ ((2 : ℝ) ^ n * q) ^ 2 := by
        have heach : ∀ a : Fin n → ZMod 2,
            (∑ b : Fin n → ZMod 2, ∑ c, ∑ d, if a = b ∧ c = d ∧ a ≠ c then q ^ 2 else 0) ≤
              (2 : ℝ) ^ n * q ^ 2 := by
          intro a
          rw [Finset.sum_eq_single a]
          · calc ∑ c : Fin n → ZMod 2, ∑ d, (if a = a ∧ c = d ∧ a ≠ c then q ^ 2 else 0)
                ≤ ∑ c : Fin n → ZMod 2, q ^ 2 := by
                  refine Finset.sum_le_sum fun c _ => ?_
                  rw [Finset.sum_eq_single c]
                  · split_ifs
                    · exact le_rfl
                    · exact sq_nonneg q
                  · intro d _ h; simp [Ne.symm h]
                  · intro h; exact absurd (Finset.mem_univ c) h
              _ = (2 : ℝ) ^ n * q ^ 2 := by simp [ZMod.card]
          · intro b _ h
            refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by simp [Ne.symm h]
          · intro h; exact absurd (Finset.mem_univ a) h
        calc ∑ a : Fin n → ZMod 2, ∑ b, ∑ c, ∑ d, (if a = b ∧ c = d ∧ a ≠ c then q ^ 2 else 0)
            ≤ ∑ _a : Fin n → ZMod 2, (2 : ℝ) ^ n * q ^ 2 := Finset.sum_le_sum fun a _ => heach a
          _ = ((2 : ℝ) ^ n * q) ^ 2 := by simp [ZMod.card]; ring
      have hS3 : (∑ a : Fin n → ZMod 2, ∑ b, ∑ c, ∑ d,
          if a = c ∧ b = d ∧ a ≠ b then q ^ 2 else 0) ≤ ((2 : ℝ) ^ n * q) ^ 2 := by
        have heq : (∑ a : Fin n → ZMod 2, ∑ b, ∑ c, ∑ d,
              if a = c ∧ b = d ∧ a ≠ b then q ^ 2 else 0) =
            (∑ a : Fin n → ZMod 2, ∑ c, ∑ b, ∑ d,
              if a = c ∧ b = d ∧ a ≠ b then q ^ 2 else 0) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
        rw [heq]; exact hS2
      have hS4 : (∑ a : Fin n → ZMod 2, ∑ b, ∑ c, ∑ d,
          if a = d ∧ b = c ∧ a ≠ b then q ^ 2 else 0) ≤ ((2 : ℝ) ^ n * q) ^ 2 := by
        have heq : (∑ a : Fin n → ZMod 2, ∑ b, ∑ c, ∑ d,
              if a = d ∧ b = c ∧ a ≠ b then q ^ 2 else 0) =
            (∑ a : Fin n → ZMod 2, ∑ d, ∑ b, ∑ c,
              if a = d ∧ b = c ∧ a ≠ b then q ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          calc ∑ c, ∑ b, ∑ d, (if a = d ∧ b = c ∧ a ≠ b then q ^ 2 else 0)
              = ∑ c, ∑ d, ∑ b, (if a = d ∧ b = c ∧ a ≠ b then q ^ 2 else 0) :=
                Finset.sum_congr rfl fun c _ => Finset.sum_comm
            _ = ∑ d, ∑ c, ∑ b, (if a = d ∧ b = c ∧ a ≠ b then q ^ 2 else 0) := Finset.sum_comm
            _ = ∑ d, ∑ b, ∑ c, (if a = d ∧ b = c ∧ a ≠ b then q ^ 2 else 0) :=
                Finset.sum_congr rfl fun d _ => Finset.sum_comm
        rw [heq]; exact hS2
      simp_rw [Finset.sum_add_distrib]
      rw [hMq] at hS1 hS2 hS3 hS4
      norm_num at hS2 hS3 hS4
      linarith
    exact (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => hterm_le a b c d).trans hbound_sum
  -- Combine via `48 u² - u⁴ ≤ 128 |u|`!
  have hcomb : 48 * ((∑ ps, (∑ x : Fin n → ZMod 2, Z ps x) ^ 2) / P_all) -
      ((∑ ps, (∑ x : Fin n → ZMod 2, Z ps x) ^ 4) / P_all) ≤
      128 * ((∑ ps, |∑ x : Fin n → ZMod 2, Z ps x|) / P_all) := by
    rw [← mul_div_assoc, ← sub_div, ← mul_div_assoc, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun ps _ => quartic_le_abs (∑ x : Fin n → ZMod 2, Z ps x)) hP_pos.le
  simp_rw [hNy_eq]
  linarith

/-- **Sharpness counterexample for Theorem 8.4 (`thm:extr-multi-output`) at
`d = 8, k = n, t = n - 1`**:
under all literal hypotheses of `thm:extr-multi-output` (`k = n ≥ 5 log₂ n`, `d = 8 ≥ 6`,
`t = n - 1 < k`, `𝒳 = 𝒴 = {U_n}`, `ε' = 0`, `ε = (16 / n^{1/4})^8 ≤ 1/4`), the probability that
`t = n - 1` independent random degree-8 polynomials form a `(t ε)`-extractor for `{U_n}` is
strictly smaller than the literal claimed lower bound
`1 - |𝒳| · exp(3n + t + 1 - 30 (k - 2t)^{d/2} / n²)` for all sufficiently large `n`. -/
theorem counterexample_extrMultiOutput_large_t :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let d : ℕ := 8
      let k : ℕ := n
      let t : ℕ := n - 1
      let 𝒳 : Finset (PMF (Fin n → ZMod 2)) := {Cslib.Probability.PMF.uniformOfFintype _}
      let 𝒴 : Set (PMF (Fin n → ZMod 2)) := (𝒳 : Set _)
      let ε : ℝ := (2 * (d : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d
      5 * Real.logb 2 n ≤ (k : ℝ) ∧
      t < k ∧
      (∀ X ∈ 𝒳, (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy X) ∧
      (∀ Y ∈ 𝒴, IsCloseToConvexComb (𝒳 : Set _) 0 Y) ∧
      ε ≤ 1 / 4 ∧
      ((Cslib.Probability.PMF.uniformOfFintype (Fin t → F2Poly n d)).toOuterMeasure
        {ps : Fin t → F2Poly n d |
          IsDetExtractor (fun x j => MvPolynomial.eval x (ps j).1) 𝒴 k ((t : ℝ) * ε)}).toReal <
        1 - (𝒳.card : ℝ) *
          Real.exp (3 * n + t + 1 - 30 * ((k : ℝ) - 2 * t) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) := by
  classical
  refine ⟨2 ^ 40, fun n hn => ?_⟩
  dsimp only
  set t : ℕ := n - 1
  set ε : ℝ := (2 * (8 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 4)) ^ 8
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn40 : (2 : ℝ) ^ 40 ≤ (n : ℝ) := by exact_mod_cast hn
  -- Compute `ε = 2^32 / n^2`.
  have hε_eq : ε = (2 : ℝ) ^ 32 / (n : ℝ) ^ 2 := by
    have hbase : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 8 = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_rpos.le]; norm_num
    dsimp only [ε]
    rw [div_pow, hbase]
    norm_num
  have h5log : 5 * Real.logb 2 n ≤ (n : ℝ) := by
    rw [Real.logb, ← mul_div_assoc, div_le_iff₀ (Real.log_pos (by norm_num))]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlog_n : Real.log (n : ℝ) ≤ (n : ℝ) / 20 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / 40 by positivity)
      rw [Real.log_div hn_rpos.ne' (by norm_num)] at h
      have hlog40 : Real.log 40 ≤ 4 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h1 : (2.7 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
        have h4 : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
        rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith
      have hn120 : (120 : ℝ) ≤ n := by linarith [show (120 : ℝ) ≤ (2 : ℝ) ^ 40 by norm_num]
      linarith
    nlinarith
  have hε_le : ε ≤ 1 / 4 := by
    rw [hε_eq, div_le_iff₀ (by positivity)]
    nlinarith [show (2 : ℝ) ^ 40 ≤ (n : ℝ) from hn40]
  have hminEnt : (n : ℝ) ≤ Cslib.Probability.PMF.minEntropy
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)) := by
    rw [Cslib.Probability.PMF.le_minEntropy_iff]
    intro x
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
  let 𝒳₀ : Finset (PMF (Fin n → ZMod 2)) :=
    {Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)}
  have hclose : ∀ Y ∈ (𝒳₀ : Set (PMF (Fin n → ZMod 2))),
      IsCloseToConvexComb (𝒳₀ : Set (PMF (Fin n → ZMod 2))) 0 Y := by
    intro Y hY
    rw [isCloseToConvexComb_iff]
    refine ⟨Y, isConvexComb_iff.mpr ⟨Unit, inferInstance, PMF.pure (), fun _ => Y,
      fun _ _ => hY, by simp⟩, by simp⟩
  refine ⟨h5log, by omega, fun X hX => by simpa [Finset.mem_singleton.mp hX] using hminEnt,
    hclose, hε_le, ?_⟩
  -- Core probabilistic lower bound: `E_{ps}[dist(p(U_n), U_{n-1})] ≥ 29 / 256`.
  let P_all : ℝ := (Fintype.card (Fin t → F2Poly n 8) : ℝ)
  have hP_pos : 0 < P_all := Nat.cast_pos.mpr Fintype.card_pos
  let q : ℝ := ((2 : ℝ) ^ t)⁻¹
  -- Relate `dist(p(U_n), U_{n-1})` to `∑_y |N_y - 2|`.
  have hdist_eq : ∀ ps : Fin t → F2Poly n 8,
      dist ((Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)).map
          (fun x j => MvPolynomial.eval x (ps j).1))
        (Cslib.Probability.PMF.uniformOfFintype (Fin t → ZMod 2)) =
      (1 / 4 : ℝ) * q * ∑ y : Fin t → ZMod 2,
        |((Finset.univ.filter fun x : Fin n → ZMod 2 =>
            (fun j => MvPolynomial.eval x (ps j).1) = y).card : ℝ) - 2| := by
    intro ps
    rw [Cslib.Probability.PMF.dist_eq, Finset.mul_sum, div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [uniformOfFintype_map_apply_eq,
      Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hcard_n : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by
      simp [ZMod.card]
    have hcard_t : (Fintype.card (Fin t → ZMod 2) : ℝ) = (2 : ℝ) ^ t := by
      simp [ZMod.card]
    have hfib : Nat.card {x : Fin n → ZMod 2 // (fun j => MvPolynomial.eval x (ps j).1) = y} =
        (Finset.univ.filter fun x : Fin n → ZMod 2 =>
          (fun j => MvPolynomial.eval x (ps j).1) = y).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard_n, hcard_t, hfib]
    have h2n_eq : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ t := by
      have : n = t + 1 := by omega
      rw [this, pow_succ, mul_comm]
    have hdiff : ((Finset.univ.filter fun x : Fin n → ZMod 2 =>
          (fun j => MvPolynomial.eval x (ps j).1) = y).card : ℝ) / (2 : ℝ) ^ n -
          ((2 : ℝ) ^ t)⁻¹ =
        ((1 / 2 : ℝ) * q) * (((Finset.univ.filter fun x : Fin n → ZMod 2 =>
          (fun j => MvPolynomial.eval x (ps j).1) = y).card : ℝ) - 2) := by
      rw [h2n_eq]; dsimp only [q]; field_simp
    rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * q)]
    ring
  -- Average TV distance is at least `29 / 256`.
  have hEdist : (29 / 256 : ℝ) ≤
      (∑ ps : Fin t → F2Poly n 8,
        dist ((Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)).map
            (fun x j => MvPolynomial.eval x (ps j).1))
          (Cslib.Probability.PMF.uniformOfFintype (Fin t → ZMod 2))) / P_all := by
    simp_rw [hdist_eq, ← Finset.mul_sum, mul_div_assoc]
    rw [Finset.sum_comm, Finset.sum_div]
    calc (29 / 256 : ℝ)
        = (1 / 4 : ℝ) * q * ((2 : ℝ) ^ t * (29 / 64 : ℝ)) := by dsimp only [q]; field_simp; ring
      _ = (1 / 4 : ℝ) * q * ∑ _y : Fin t → ZMod 2, (29 / 64 : ℝ) := by
          simp [ZMod.card]
      _ ≤ (1 / 4 : ℝ) * q * ∑ y : Fin t → ZMod 2,
            (∑ ps : Fin t → F2Poly n 8,
              |((Finset.univ.filter fun x : Fin n → ZMod 2 =>
                  (fun j => MvPolynomial.eval x (ps j).1) = y).card : ℝ) - 2|) / P_all := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun y _ => avg_fiber_abs_sub_two_ge rfl hn y) (by positivity)
  -- Reverse Markov: `Pr[good] ≤ 227 / 255`.
  set τ : ℝ := (t : ℝ) * ε
  have hτ_le : τ ≤ 1 / 256 := by
    have ht_le_n : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    calc τ = (t : ℝ) * ((2 : ℝ) ^ 32 / (n : ℝ) ^ 2) := by dsimp only [τ]; rw [hε_eq]
      _ ≤ (n : ℝ) * ((2 : ℝ) ^ 32 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right ht_le_n (by positivity)
      _ = (2 : ℝ) ^ 32 / (n : ℝ) := by field_simp
      _ ≤ (2 : ℝ) ^ 32 / (2 : ℝ) ^ 40 := by gcongr
      _ = 1 / 256 := by norm_num
  let Good : Finset (Fin t → F2Poly n 8) :=
    Finset.univ.filter fun ps =>
      IsDetExtractor (fun x j => MvPolynomial.eval x (ps j).1)
        (({Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)} : Finset _) : Set _) n τ
  have hprob_le :
      ((Cslib.Probability.PMF.uniformOfFintype (Fin t → F2Poly n 8)).toOuterMeasure
        {ps : Fin t → F2Poly n 8 |
          IsDetExtractor (fun x j => MvPolynomial.eval x (ps j).1)
            (({Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)} : Finset _) : Set _)
            n τ}).toReal ≤ 227 / 255 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hfilt : (Finset.univ.filter fun ps : Fin t → F2Poly n 8 =>
        ps ∈ {ps : Fin t → F2Poly n 8 |
          IsDetExtractor (fun x j => MvPolynomial.eval x (ps j).1)
            (({Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)} : Finset _) : Set _)
            n τ}) = Good := rfl
    rw [hfilt]
    change (Good.card : ℝ) / P_all ≤ 227 / 255
    have hsum_ub : (∑ ps : Fin t → F2Poly n 8,
        dist ((Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)).map
            (fun x j => MvPolynomial.eval x (ps j).1))
          (Cslib.Probability.PMF.uniformOfFintype (Fin t → ZMod 2))) ≤
        (Good.card : ℝ) * (1 / 256 : ℝ) + (P_all - (Good.card : ℝ)) * 1 := by
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun ps : Fin t → F2Poly n 8 => ps ∈ Good)
        (fun ps => dist ((Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)).map
            (fun x j => MvPolynomial.eval x (ps j).1))
          (Cslib.Probability.PMF.uniformOfFintype (Fin t → ZMod 2)))
      have hf1 : Finset.univ.filter (fun ps => ps ∈ Good) = Good := by ext; simp
      rw [hf1] at hsplit
      rw [← hsplit]
      have h1 : ∑ ps ∈ Good,
          dist ((Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)).map
              (fun x j => MvPolynomial.eval x (ps j).1))
            (Cslib.Probability.PMF.uniformOfFintype (Fin t → ZMod 2)) ≤
          (Good.card : ℝ) * (1 / 256 : ℝ) := by
        calc ∑ ps ∈ Good, _ ≤ ∑ _ps ∈ Good, (1 / 256 : ℝ) := by
              refine Finset.sum_le_sum fun ps hps => ?_
              have hdet := isDetExtractor_iff.mp (Finset.mem_filter.mp hps).2
              have hfor := isDetExtractorFor_iff.mp (hdet _ (by simp) hminEnt)
              exact hfor.trans hτ_le
          _ = (Good.card : ℝ) * (1 / 256 : ℝ) := by simp
      have h2 : ∑ ps ∈ Finset.univ.filter (fun ps => ps ∉ Good),
          dist ((Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)).map
              (fun x j => MvPolynomial.eval x (ps j).1))
            (Cslib.Probability.PMF.uniformOfFintype (Fin t → ZMod 2)) ≤
          (P_all - (Good.card : ℝ)) * 1 := by
        have hcompl := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin t → F2Poly n 8)))
          (p := fun ps => ps ∈ Good)
        rw [hf1, Finset.card_univ] at hcompl
        have hcast : ((Finset.univ.filter fun ps => ps ∉ Good).card : ℝ) =
            P_all - (Good.card : ℝ) := by
          have : (Good.card : ℝ) + ((Finset.univ.filter fun ps => ps ∉ Good).card : ℝ) = P_all := by
            dsimp only [P_all]; exact_mod_cast hcompl
          linarith
        calc ∑ ps ∈ Finset.univ.filter (fun ps => ps ∉ Good), _
            ≤ ∑ _ps ∈ Finset.univ.filter (fun ps => ps ∉ Good), (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => Cslib.Probability.PMF.dist_le_one _ _
          _ = ((Finset.univ.filter fun ps => ps ∉ Good).card : ℝ) * 1 := by simp
          _ = (P_all - (Good.card : ℝ)) * 1 := by rw [hcast]
      linarith
    have hdiv_ub : (29 / 256 : ℝ) ≤
        ((Good.card : ℝ) / P_all) * (1 / 256 : ℝ) + (1 - (Good.card : ℝ) / P_all) := by
      have h := div_le_div_of_nonneg_right hsum_ub hP_pos.le
      have hrew : ((Good.card : ℝ) * (1 / 256 : ℝ) + (P_all - (Good.card : ℝ)) * 1) / P_all =
          ((Good.card : ℝ) / P_all) * (1 / 256 : ℝ) + (1 - (Good.card : ℝ) / P_all) := by
        field_simp [hP_pos.ne']
      linarith
    linarith
  -- Compare `227 / 255 < 1 - exp(3n + t + 1 - 30 (n - 2t)^4 / n²)`.
  have hrhs_gt : (227 / 255 : ℝ) <
      1 - (({Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)} : Finset _).card : ℝ) *
        Real.exp (3 * n + t + 1 - 30 * ((n : ℝ) - 2 * t) ^ ((8 : ℝ) / 2) / (n : ℝ) ^ 2) := by
    rw [Finset.card_singleton, Nat.cast_one, one_mul]
    have hpow4 : ((n : ℝ) - 2 * (t : ℝ)) ^ ((8 : ℝ) / 2) = ((n : ℝ) - 2) ^ 4 := by
      have h82 : ((8 : ℝ) / 2) = ((4 : ℕ) : ℝ) := by norm_num
      have ht_cast : (t : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [h82, Real.rpow_natCast, ht_cast]
      ring
    rw [hpow4]
    have hexp_le : 3 * (n : ℝ) + (t : ℝ) + 1 - 30 * ((n : ℝ) - 2) ^ 4 / (n : ℝ) ^ 2 ≤ -10 := by
      have ht_cast : (t : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [ht_cast]
      have hn2_ge : (n : ℝ) / 2 ≤ (n : ℝ) - 2 := by linarith
      have h4_ge : ((n : ℝ) / 2) ^ 4 ≤ ((n : ℝ) - 2) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hn2_ge 4
      have hdiv_ge : (n : ℝ) ^ 2 ≤ 30 * ((n : ℝ) - 2) ^ 4 / (n : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have : ((n : ℝ) / 2) ^ 4 = (n : ℝ) ^ 4 / 16 := by ring
        nlinarith [show (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = (n : ℝ) ^ 4 by ring]
      nlinarith
    have hexp_lt : Real.exp (3 * (n : ℝ) + (t : ℝ) + 1 - 30 * ((n : ℝ) - 2) ^ 4 / (n : ℝ) ^ 2) <
        1 / 100 := by
      have h1 : Real.exp (3 * (n : ℝ) + (t : ℝ) + 1 - 30 * ((n : ℝ) - 2) ^ 4 / (n : ℝ) ^ 2) ≤
          Real.exp (-10) := Real.exp_le_exp.mpr hexp_le
      have h2 : (100 : ℝ) < Real.exp 10 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
        have h10 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he 10
        rw [← Real.exp_nat_mul] at h10; norm_num at h10; linarith
      rw [Real.exp_neg] at h1
      have : (Real.exp 10)⁻¹ < 1 / 100 := by
        rw [one_div]; exact inv_strictAnti₀ (by norm_num) h2
      linarith
    linarith
  exact lt_of_le_of_lt hprob_le hrhs_gt

end CaseOneCounterexamples

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Joint non-vacuity witness for `hilbertFunc_f2_ge_chooseLe`, `min_hilbertFunc_fq_eq`,
and `card_degClosure_le_closureBound` on a concrete 4-element subset of `𝔽_2^3`. -/
theorem nonvacuity_hilbert_and_closure :
    ∃ (S : Finset (Fin 3 → ZMod 2)),
      S.Nonempty ∧ S.card = 4 ∧
      chooseLe (Nat.log 2 S.card) 1 ≤ hilbertFunc (S : Set (Fin 3 → ZMod 2)) 1 ∧
      (degClosure 1 (S : Set (Fin 3 → ZMod 2))).ncard ≤ closureBound 3 2 1 S.card := by
  let S : Finset (Fin 3 → ZMod 2) :=
    Finset.univ.filter fun x => x 0 = 0
  have hcard : S.card = 4 := by decide
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨S, hne, hcard, hilbertFunc_f2_ge_chooseLe hne, by
    simpa [ZMod.card] using card_degClosure_le_closureBound S 1⟩

/-- Joint non-vacuity witness for `prob_good_subset_ge` and `prob_mem_good_subset_bounds`
on `S = 𝔽_2^4` with `d = 1, ℓ = 1` (`m = 2`, `δ = 4 / 16 = 1/4 < 1`). -/
theorem nonvacuity_fullHilbert_cover :
    let S : Finset (Fin 4 → ZMod 2) := Finset.univ
    (chooseLe 1 1 : ℝ) * (2 : ℝ) ^ 1 / (S.card : ℝ) < 1 ∧ S.Nonempty := by
  refine ⟨?_, Finset.univ_nonempty⟩
  have h1 : chooseLe 1 1 = 2 := by rw [chooseLe_eq_sum]; decide
  have h2 : (Finset.univ : Finset (Fin 4 → ZMod 2)).card = 16 := by decide
  rw [h1, h2]; norm_num

/-- Joint non-vacuity witness for `prob_isBitExtractor_convex_ge`,
`prob_isDetExtractor_multiOutput_ge`, and `prob_isDetExtractor_multiOutput_quarter_ge`
on non-degenerate uniform sources over `𝔽_2^n`. -/
theorem nonvacuity_multiOutput_extractors :
    ∃ (n d k t : ℕ) (𝒳 : Finset (PMF (Fin n → ZMod 2))),
      2 ^ 100 ≤ n ∧ 6 ≤ d ∧ 4 * t ≤ k ∧
      5 * Real.logb 2 n ≤ ((k - 2 * t : ℕ) : ℝ) ∧
      (∀ X ∈ 𝒳, (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy X) ∧
      (2 * (d : ℝ) / ((k - 2 * t : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ d ≤ 1 / 4 ∧
      (2 * (d : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d ≤ 1 / 4 := by
  set n : ℕ := 2 ^ 100
  set d : ℕ := 6
  set k : ℕ := n
  set t : ℕ := 2 ^ 98
  let 𝒳 : Finset (PMF (Fin n → ZMod 2)) := {Cslib.Probability.PMF.uniformOfFintype _}
  have hk2t : k - 2 * t = 2 ^ 99 := by
    have h1 : k = 2 ^ 99 + 2 ^ 99 := by
      change 2 ^ 100 = 2 ^ 99 + 2 ^ 99
      rw [show (100 : ℕ) = 99 + 1 from rfl, pow_succ, mul_two]
    have h2 : 2 * t = 2 ^ 99 := by
      change 2 * 2 ^ 98 = 2 ^ 99
      exact (pow_succ' 2 98).symm
    rw [h1, h2, Nat.add_sub_cancel]
  have h4t : 4 * t ≤ k := by
    have h1 : 4 * t = k := by
      change 4 * 2 ^ 98 = 2 ^ 100
      rw [show (100 : ℕ) = 2 + 98 from rfl, pow_add]; rfl
    exact le_of_eq h1
  have hlog : Real.logb 2 (n : ℝ) = 100 := by
    have hn_r : (n : ℝ) = (2 : ℝ) ^ (100 : ℕ) := by
      change ((2 ^ 100 : ℕ) : ℝ) = (2 : ℝ) ^ (100 : ℕ)
      rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hn_r, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_ofNat]
  have hminEnt : ∀ X ∈ 𝒳, (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy X := by
    intro X hX
    rw [Finset.mem_singleton.mp hX, Cslib.Probability.PMF.le_minEntropy_iff]
    intro x
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hq_ge : (2 : ℝ) ^ 24 ≤ ((k - 2 * t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [hk2t]
    have hle : ((2 : ℝ) ^ 24) ^ (4 : ℕ) ≤ ((2 ^ 99 : ℕ) : ℝ) := by
      rw [← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 24 * 4 ≤ 99)
    have h := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hc : (((2 : ℝ) ^ 24) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ 24 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rwa [hc] at h
  have hε1 : (2 * (d : ℝ) / ((k - 2 * t : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ d ≤ 1 / 4 := by
    have hbase : 2 * (d : ℝ) / ((k - 2 * t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      dsimp only [d]; linarith [show (2 : ℝ) ^ 24 = 16777216 by norm_num]
    calc (2 * (d : ℝ) / ((k - 2 * t : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ d
        ≤ (1 / 2 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ ≤ 1 / 4 := by dsimp only [d]; norm_num
  have hε2 : (2 * (d : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d ≤ 1 / 4 := by
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ d) hε1
    gcongr
    exact_mod_cast Nat.sub_le k (2 * t)
  have h5log : 5 * Real.logb 2 (n : ℝ) ≤ ((k - 2 * t : ℕ) : ℝ) := by
    rw [hlog, hk2t, Nat.cast_pow, Nat.cast_ofNat]
    calc (5 : ℝ) * 100 ≤ (2 : ℝ) ^ (9 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (99 : ℕ) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide)
  exact ⟨n, d, k, t, 𝒳, le_rfl, le_rfl, h4t, h5log, hminEnt, hε1, hε2⟩

end NonVacuityWitnesses

end Papers.arxiv_2405_10277
