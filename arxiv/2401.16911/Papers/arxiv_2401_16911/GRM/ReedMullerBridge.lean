module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José Joaquín Bernal, "Generalized Reed-Muller codes: A new construction of information sets",
   arXiv:2401.16911 (v1), https://arxiv.org/abs/2401.16911. Original paper copyright (c) 2024
   José Joaquín Bernal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2401_16911.GRM.Basic
public import PaperLib.InformationTheory.Coding.ReedMuller.AffineAction
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Equivalence of Extended-Cyclic and Multivariate GRM Codes and Affine Invariance

Connects the paper's extended-cyclic defining-set model `grmCode` of Generalized Reed-Muller
codes $R_q(\rho, m)$ (Definition 15, `\label{defRM}`) to the canonical multivariate
Reed-Muller code `TauCeti.reedMullerCode` (`PaperLib.InformationTheory.Coding.ReedMuller.Basic`),
and deduces affine invariance (`isAffineInvariantCode_grmCode`) from
`TauCeti.aglFuncRep_mem_reedMullerCode`.

## Main declarations

* `Papers.«arxiv-2401.16911».grmCode_eq_reindex_reedMullerCode`:
  `grmCode F (Fintype.card F) m ρ α` equals `TauCeti.reedMullerCode F (ρ : ℤ) m` reindexed via
  `(fieldExpEnum (Fintype.card F ^ m - 1) hα hcard).trans b.equivFun.toEquiv`.
* `Papers.«arxiv-2401.16911».isAffineInvariantCode_grmCode`:
  every $R_q(\rho, m)$ with $0 < m$ and $\rho < m(q - 1)$ satisfies `IsAffineInvariantCode`.

## Source correspondence

* `main.tex`: Section IV (`\label{GRMcodes}`, lines 253–267 and
  Definition 15 `\label{defRM}`, lines 311–314).
-/

public section

namespace Papers.arxiv_2401_16911

open Finset

section ReedMullerBridge

variable {F E : Type*}

private lemma sum_pow_char_pow {E ι : Type*} [CommRing E] (p t : ℕ) [Fact (Nat.Prime p)]
    [CharP E p] (s : Finset ι) (f : ι → E) :
    (∑ j ∈ s, f j) ^ (p ^ t) = ∑ j ∈ s, (f j) ^ (p ^ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero t (Fact.out : Nat.Prime p).ne_zero)]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, add_pow_char_pow, ih]

private lemma finset_sum_pow_card_pow [Field F] [Fintype F] [Field E] [Algebra F E] {ι : Type*}
    (s : Finset ι) (f : ι → E) (r : ℕ) :
    (∑ j ∈ s, f j) ^ (Fintype.card F ^ r) = ∑ j ∈ s, (f j) ^ (Fintype.card F ^ r) := by
  have hcharF : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨k, hp_prime, hcard⟩ := FiniteField.card F (ringChar F)
  have : Fact (Nat.Prime (ringChar F)) := ⟨hp_prime⟩
  have : CharP E (ringChar F) := (RingHom.charP_iff_charP (algebraMap F E) (ringChar F)).mp hcharF
  rw [hcard, ← pow_mul]
  exact sum_pow_char_pow (ringChar F) (↑k * r) s f

private lemma totalDegree_finset_sum_le {R σ ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) {d : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (ih ?_))
    · exact hf a (Finset.mem_insert_self a s)
    · exact fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

private lemma totalDegree_finset_prod_le {R σ ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

private noncomputable def mapCoeffLinear {F E : Type*} [CommSemiring F] [CommSemiring E]
    [Algebra F E] (m : ℕ) (ψ : E →ₗ[F] F) (Q : MvPolynomial (Fin m) E) :
    MvPolynomial (Fin m) F :=
  ∑ d ∈ Q.support, MvPolynomial.monomial d (ψ (Q.coeff d))

private lemma totalDegree_mapCoeffLinear_le {F E : Type*} [CommSemiring F] [CommSemiring E]
    [Algebra F E] (m : ℕ) (ψ : E →ₗ[F] F) (Q : MvPolynomial (Fin m) E) :
    (mapCoeffLinear m ψ Q).totalDegree ≤ Q.totalDegree := by
  rw [mapCoeffLinear]
  refine totalDegree_finset_sum_le Q.support _ fun d hd ↦ ?_
  exact le_trans (MvPolynomial.totalDegree_monomial_le d _) (MvPolynomial.le_totalDegree hd)

private lemma eval_mapCoeffLinear [Field F] [Field E] [Algebra F E] (m : ℕ) (ψ : E →ₗ[F] F)
    (Q : MvPolynomial (Fin m) E) (y : Fin m → F) :
    MvPolynomial.eval y (mapCoeffLinear m ψ Q) =
      ψ (MvPolynomial.eval (fun j ↦ algebraMap F E (y j)) Q) := by
  rw [mapCoeffLinear, map_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, mul_comm (Q.coeff d)]
  simp only [Finsupp.prod]
  have hprod :
      (∏ j ∈ d.support, algebraMap F E (y j) ^ d j) =
        algebraMap F E (∏ j ∈ d.support, y j ^ d j) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ (map_pow _ _ _).symm
  rw [hprod, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma basis_symm_pow_eq_eval [Field F] [Fintype F] [Field E] [Algebra F E] {m : ℕ}
    (b : Module.Basis (Fin m) F E) (s : ℕ) (hs : s < Fintype.card F ^ m) :
    ∃ Q : MvPolynomial (Fin m) E,
      Q.totalDegree ≤ qWeight (Fintype.card F) s ∧
        ∀ y : Fin m → F,
          MvPolynomial.eval (fun j ↦ algebraMap F E (y j)) Q = (b.equivFun.symm y) ^ s := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  let k : Fin m → ℕ := fun r ↦ (s / q ^ r.1) % q
  let L : ℕ → MvPolynomial (Fin m) E := fun r ↦
    ∑ j : Fin m, MvPolynomial.C ((b j) ^ (q ^ r)) * MvPolynomial.X j
  let Q : MvPolynomial (Fin m) E := ∏ r : Fin m, (L r.1) ^ (k r)
  have hL_deg : ∀ r : ℕ, (L r).totalDegree ≤ 1 := fun r ↦ by
    refine totalDegree_finset_sum_le Finset.univ _ fun j _ ↦ ?_
    have hX : (MvPolynomial.X j : MvPolynomial (Fin m) E).totalDegree ≤ 1 := by
      rw [MvPolynomial.totalDegree_X]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by
      rw [MvPolynomial.totalDegree_C, zero_add]; exact hX)
  have hQ_deg : Q.totalDegree ≤ qWeight q s := by
    calc Q.totalDegree
        ≤ ∑ r : Fin m, ((L r.1) ^ (k r)).totalDegree := totalDegree_finset_prod_le _ _
      _ ≤ ∑ r : Fin m, k r * (L r.1).totalDegree :=
          Finset.sum_le_sum fun r _ ↦ MvPolynomial.totalDegree_pow _ _
      _ ≤ ∑ r : Fin m, k r * 1 :=
          Finset.sum_le_sum fun r _ ↦ Nat.mul_le_mul_left _ (hL_deg r.1)
      _ = ∑ r : Fin m, k r := by simp
      _ = ∑ r ∈ Finset.range m, (s / q ^ r) % q :=
          Fin.sum_univ_eq_sum_range (fun r ↦ (s / q ^ r) % q) m
      _ = qWeight q s := (qWeight_eq_sum_range hq hs).symm
  refine ⟨Q, hQ_deg, fun y ↦ ?_⟩
  have hy_pow : ∀ (a : F) (r : ℕ), (algebraMap F E a) ^ (q ^ r) = algebraMap F E a := by
    intro a r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, pow_mul, ih, ← map_pow, FiniteField.pow_card a]
  have hL_eval : ∀ r : ℕ,
      MvPolynomial.eval (fun j ↦ algebraMap F E (y j)) (L r) =
        (b.equivFun.symm y) ^ (q ^ r) := fun r ↦ by
    simp only [L, map_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [b.equivFun_symm_apply]
    simp_rw [Algebra.smul_def]
    rw [finset_sum_pow_card_pow Finset.univ _ r]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, hy_pow (y j) r, mul_comm]
  have hs_sum : s = ∑ r : Fin m, k r * q ^ r.1 := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ ((s / q ^ r) % q) * q ^ r) m]
    exact nat_eq_sum_digits_range hq hs
  simp only [Q, map_prod, map_pow, hL_eval]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  conv_rhs => rw [hs_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private lemma sum_digits_range_lt_pow {q m : ℕ} (i : Fin m → ℕ)
    (hi : ∀ r, i r < q) : (∑ r : Fin m, i r * q ^ r.1) < q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one]
    have hrest : (∑ r : Fin m, i r.succ * q ^ (r.1 + 1)) =
        q * ∑ r : Fin m, i r.succ * q ^ r.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_succ']; ring
    rw [hrest, pow_succ']
    have ih' := ih (fun r ↦ i r.succ) (fun r ↦ hi r.succ)
    nlinarith [hi 0]

private lemma sum_digits_range_div_mod {q m : ℕ} (hq : 1 < q) (i : Fin m → ℕ)
    (hi : ∀ r, i r < q) (s : Fin m) :
    ((∑ r : Fin m, i r * q ^ r.1) / q ^ s.1) % q = i s := by
  induction m with
  | zero => exact Fin.elim0 s
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one]
    have hrest : (∑ r : Fin m, i r.succ * q ^ (r.1 + 1)) =
        q * ∑ r : Fin m, i r.succ * q ^ r.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_succ']; ring
    rw [hrest]
    rcases s with ⟨_ | s', hs'⟩
    · simp only [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (hi 0)
    · rw [Fin.val_mk, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (hi 0), zero_add]
      exact ih (fun r ↦ i r.succ) (fun r ↦ hi r.succ) ⟨s', Nat.lt_of_succ_lt_succ hs'⟩

private lemma qWeight_sum_digits_range {q m : ℕ} (hq : 1 < q) (i : Fin m → ℕ)
    (hi : ∀ r, i r < q) : qWeight q (∑ r : Fin m, i r * q ^ r.1) = ∑ r : Fin m, i r := by
  rw [qWeight_eq_sum_range hq (sum_digits_range_lt_pow i hi),
    ← Fin.sum_univ_eq_sum_range _ m]
  refine Finset.sum_congr rfl fun s _ ↦ sum_digits_range_div_mod hq i hi s

/-- **Equivalence between extended-cyclic GRM codes and multivariate Reed-Muller codes**:
over a finite field $F$ of cardinality $q$, for $0 < m$, an extension $E / F$ with `F`-basis
$b : \mathrm{Basis}\ (\mathrm{Fin}\ m)\ F\ E$ (hence $|E| = q^m$), and a primitive $(q^m - 1)$-th
root of unity $\alpha \in E$, the code `grmCode F q m ρ α` equals `TauCeti.reedMullerCode F ρ m`
reindexed along `(fieldExpEnum (q^m - 1) hα hcard).trans b.equivFun.toEquiv`. -/
theorem grmCode_eq_reindex_reedMullerCode [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {m : ℕ} (hm : 0 < m) [NeZero (Fintype.card F ^ m - 1)]
    (b : Module.Basis (Fin m) F E) {α : E}
    (hα : IsPrimitiveRoot α (Fintype.card F ^ m - 1))
    (hcard : Fintype.card E = (Fintype.card F ^ m - 1) + 1) (ρ : ℕ) :
    grmCode F (Fintype.card F) m ρ α =
      TauCeti.reindex (TauCeti.reedMullerCode F (ρ : ℤ) m)
        ((fieldExpEnum (Fintype.card F ^ m - 1) hα hcard).trans b.equivFun.toEquiv) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hqm_pos : 1 ≤ Fintype.card F ^ m := Nat.one_le_pow m _ Fintype.card_pos
  let e : Option (ZMod (Fintype.card F ^ m - 1)) ≃ E :=
    fieldExpEnum (Fintype.card F ^ m - 1) hα hcard
  let eE : E ≃ (Fin m → F) := b.equivFun.toEquiv
  let φ : Option (ZMod (Fintype.card F ^ m - 1)) ≃ (Fin m → F) := e.trans eE
  rcases le_or_gt (m * (Fintype.card F - 1)) ρ with hρ_ge | hρ_lt
  · have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    have hr : (m * (Fintype.card F - 1) : ℤ) ≤ (ρ : ℤ) := by
      have hnat : m * (Fintype.card F - 1) ≤ ρ := hρ_ge
      have hz : ((m * (Fintype.card F - 1) : ℕ) : ℤ) ≤ (ρ : ℤ) := Int.ofNat_le.mpr hnat
      simpa [Nat.cast_mul, Nat.cast_sub hq1] using hz
    rw [grmCode_eq_top_of_le hρ_ge α, TauCeti.reedMullerCode_eq_top_of_le F hr, TauCeti.reindex_top]
  · let r' : ℕ := m * (Fintype.card F - 1) - ρ - 1
    have hdual_rm :
        (TauCeti.reedMullerCode F (ρ : ℤ) m).euclideanDual =
          TauCeti.reedMullerCode F (r' : ℤ) m := by
      rw [TauCeti.euclideanDual_reedMullerCode]
      congr 1
      have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
      have hlt' : ρ + 1 ≤ m * (Fintype.card F - 1) := hρ_lt
      have hr' : (r' : ℤ) = ((m * (Fintype.card F - 1) : ℕ) : ℤ) - 1 - (ρ : ℤ) := by
        dsimp only [r']; omega
      rw [hr', Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one]
    have hle :
        TauCeti.reindex (TauCeti.reedMullerCode F (ρ : ℤ) m) φ ≤
          grmCode F (Fintype.card F) m ρ α := by
      intro c hc
      obtain ⟨f, hf, hfc⟩ := TauCeti.mem_reindex.mp hc
      rw [mem_grmCode_iff]
      intro s hs
      rw [mem_grmDefiningSet_iff] at hs
      have hs_lt : s.val < Fintype.card F ^ m := lt_of_lt_of_le s.val_lt (Nat.sub_le _ _)
      obtain ⟨Q, hQ_deg, hQ_eval⟩ := basis_symm_pow_eq_eval b s.val hs_lt
      have heval_sum :
          evalExtendedWord α s.val c =
            ∑ x : E, algebraMap F E (f (eE x)) * x ^ s.val := by
        have hfc' : c = f ∘ φ := (funext hfc).symm
        rw [hfc']
        by_cases hs0 : s.val = 0
        · rw [hs0, evalExtendedWord_zero]
          simp only [pow_zero, mul_one]
          exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
        · have hs_pos : 0 < s.val := Nat.pos_of_ne_zero hs0
          rw [evalExtendedWord_of_pos α hs_pos, evalCyclicWord_def,
            ← Fintype.sum_equiv e (fun j ↦ algebraMap F E (f (φ j)) * e j ^ s.val)
              (fun x ↦ algebraMap F E (f (eE x)) * x ^ s.val) (fun j ↦ by simp [φ]),
            Fintype.sum_option]
          simp only [e, fieldExpEnum_none, zero_pow hs_pos.ne', mul_zero, zero_add,
            fieldExpEnum_some]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← pow_mul, ← pow_mul, mul_comm s.val i.val]
          rfl
      rw [heval_sum]
      refine b.ext_elem fun l ↦ ?_
      change b.coord l _ = b.coord l 0
      rw [map_zero]
      have hpull :
          b.coord l (∑ x : E, algebraMap F E (f (eE x)) * x ^ s.val) =
            f ⬝ᵥ TauCeti.evalFuncLinearMap F m (mapCoeffLinear m (b.coord l) Q) := by
        simp_rw [← Algebra.smul_def, map_sum, map_smul, smul_eq_mul]
        rw [dotProduct, ← Fintype.sum_equiv eE (fun x ↦ f (eE x) * b.coord l (x ^ s.val))
          (fun y ↦ f y * TauCeti.evalFuncLinearMap F m (mapCoeffLinear m (b.coord l) Q) y)
          fun x ↦ ?_]
        rw [TauCeti.evalFuncLinearMap_apply, eval_mapCoeffLinear, hQ_eval]
        simp [eE]
      rw [hpull]
      have hg_deg : (mapCoeffLinear m (b.coord l) Q).totalDegree ≤ r' := by
        have h1 : qWeight (Fintype.card F) s.val ≤ r' := by
          dsimp only [r']; omega
        exact le_trans (totalDegree_mapCoeffLinear_le m (b.coord l) Q) (le_trans hQ_deg h1)
      have hg_mem :
          TauCeti.evalFuncLinearMap F m (mapCoeffLinear m (b.coord l) Q) ∈
            (TauCeti.reedMullerCode F (ρ : ℤ) m).euclideanDual := by
        rw [hdual_rm]
        exact TauCeti.eval_mem_reedMullerCode_of_totalDegree_le F hg_deg
      exact Submodule.mem_euclideanDual.mp hg_mem f hf
    have hcop : Nat.Coprime (Fintype.card F) (Fintype.card F ^ m - 1) := coprime_pow_sub_one hq hm
    have hdim_grm :
        Module.finrank F (grmCode F (Fintype.card F) m ρ α) =
          (Fintype.card F ^ m - 1) - (puncturedGRMDefiningSet (Fintype.card F) m ρ).card := by
      rw [grmCode_eq_parityExtension_puncturedGRMCode hρ_lt α, TauCeti.finrank_parityExtension,
        puncturedGRMCode_def, finrank_cyclicCodeOfDefiningSet hcop hα _
          (isCyclotomicCosetClosed_puncturedGRMDefiningSet hq hm ρ)]
    have hdim_rm :
        Module.finrank F (TauCeti.reindex (TauCeti.reedMullerCode F (ρ : ℤ) m) φ) =
          ((Finset.range (Fintype.card F ^ m)).filter
            (fun k ↦ m * (Fintype.card F - 1) - ρ ≤ qWeight (Fintype.card F) k)).card := by
      rw [TauCeti.finrank_reindex, TauCeti.finrank_reedMullerCode]
      have hcard_exp :
          ((TauCeti.reducedExponents (Fintype.card F) m).filter
              (fun i ↦ (∑ j, i j : ℤ) ≤ ρ)).card =
            ((Finset.range (Fintype.card F ^ m)).filter
              (fun k ↦ qWeight (Fintype.card F) k ≤ ρ)).card := by
        refine Finset.card_bij (fun i _ ↦ ∑ r : Fin m, i r * Fintype.card F ^ r.1) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter, TauCeti.mem_reducedExponents_iff] at hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (sum_digits_range_lt_pow i hi.1), ?_⟩
          rw [qWeight_sum_digits_range hq i hi.1]
          exact_mod_cast hi.2
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.mem_filter, TauCeti.mem_reducedExponents_iff] at hi₁ hi₂
          ext s
          rw [← sum_digits_range_div_mod hq i₁ hi₁.1 s, heq,
            sum_digits_range_div_mod hq i₂ hi₂.1 s]
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_range] at hk
          refine ⟨fun r : Fin m ↦ (k / Fintype.card F ^ r.1) % Fintype.card F,
            Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
          · rw [TauCeti.mem_reducedExponents_iff]
            exact fun r ↦ Nat.mod_lt _ (by omega)
          · have hsum :
                (∑ r : Fin m, (k / Fintype.card F ^ r.1) % Fintype.card F) =
                  qWeight (Fintype.card F) k := by
              rw [Fin.sum_univ_eq_sum_range
                  (fun r ↦ (k / Fintype.card F ^ r) % Fintype.card F) m,
                ← qWeight_eq_sum_range hq hk.1]
            exact_mod_cast hsum.symm ▸ hk.2
          · rw [Fin.sum_univ_eq_sum_range
                (fun r ↦ ((k / Fintype.card F ^ r) % Fintype.card F) * Fintype.card F ^ r) m]
            exact (nat_eq_sum_digits_range hq hk.1).symm
      rw [hcard_exp]
      refine Finset.card_bij (fun k _ ↦ Fintype.card F ^ m - 1 - k) ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter, Finset.mem_range] at hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rw [qWeight_sub_of_le hq (by omega)]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
        omega
      · intro k hk
        rw [Finset.mem_filter, Finset.mem_range] at hk
        refine ⟨Fintype.card F ^ m - 1 - k,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
        rw [qWeight_sub_of_le hq (by omega)]
        omega
    have hcard_range :
        ((Finset.range (Fintype.card F ^ m)).filter
            (fun k ↦ m * (Fintype.card F - 1) - ρ ≤ qWeight (Fintype.card F) k)).card =
          (Fintype.card F ^ m - 1) - (puncturedGRMDefiningSet (Fintype.card F) m ρ).card := by
      have hsplit :
          (Finset.range (Fintype.card F ^ m)).filter
              (fun k ↦ m * (Fintype.card F - 1) - ρ ≤ qWeight (Fintype.card F) k) =
            insert (Fintype.card F ^ m - 1)
              ((Finset.range (Fintype.card F ^ m - 1)).filter
                (fun k ↦ m * (Fintype.card F - 1) - ρ ≤ qWeight (Fintype.card F) k)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨hk, hwt⟩
          rcases eq_or_lt_of_le (by omega : k ≤ Fintype.card F ^ m - 1) with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hlt, hwt⟩
        · rintro (rfl | ⟨hk, hwt⟩)
          · exact ⟨by omega, by rw [qWeight_pow_sub_one hq]; omega⟩
          · exact ⟨by omega, hwt⟩
      have hnot_mem : Fintype.card F ^ m - 1 ∉
          (Finset.range (Fintype.card F ^ m - 1)).filter
            (fun k ↦ m * (Fintype.card F - 1) - ρ ≤ qWeight (Fintype.card F) k) := by
        simp
      have hcompl :
          ((Finset.range (Fintype.card F ^ m - 1)).filter
              (fun k ↦ m * (Fintype.card F - 1) - ρ ≤ qWeight (Fintype.card F) k)).card +
            ((Finset.range (Fintype.card F ^ m - 1)).filter
              (fun k ↦ qWeight (Fintype.card F) k < m * (Fintype.card F - 1) - ρ)).card =
            Fintype.card F ^ m - 1 := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := Finset.range (Fintype.card F ^ m - 1))
          (p := fun k ↦ m * (Fintype.card F - 1) - ρ ≤ qWeight (Fintype.card F) k)
        rw [Finset.card_range] at hpart
        simp_rw [not_le] at hpart
        exact hpart
      have hlow :
          ((Finset.range (Fintype.card F ^ m - 1)).filter
              (fun k ↦ qWeight (Fintype.card F) k < m * (Fintype.card F - 1) - ρ)).card =
            1 + (puncturedGRMDefiningSet (Fintype.card F) m ρ).card := by
        have hpart0 :
            (Finset.range (Fintype.card F ^ m - 1)).filter
                (fun k ↦ qWeight (Fintype.card F) k < m * (Fintype.card F - 1) - ρ) =
              insert 0 ((puncturedGRMDefiningSet (Fintype.card F) m ρ).image ZMod.val) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image,
            mem_puncturedGRMDefiningSet_iff]
          constructor
          · rintro ⟨hk, hwt⟩
            rcases eq_or_ne k 0 with rfl | hk0
            · exact Or.inl rfl
            · refine Or.inr ⟨(k : ZMod (Fintype.card F ^ m - 1)), ?_, ZMod.val_natCast_of_lt hk⟩
              rw [ZMod.val_natCast_of_lt hk]
              exact ⟨Nat.pos_of_ne_zero hk0, hwt⟩
          · rintro (rfl | ⟨z, ⟨hz0, hwt⟩, rfl⟩)
            · exact ⟨NeZero.pos _, by rw [qWeight_zero]; omega⟩
            · exact ⟨z.val_lt, hwt⟩
        have h0_not : 0 ∉ (puncturedGRMDefiningSet (Fintype.card F) m ρ).image ZMod.val := by
          simp only [Finset.mem_image, mem_puncturedGRMDefiningSet_iff]
          rintro ⟨z, ⟨hz0, _⟩, hval⟩
          omega
        rw [hpart0, Finset.card_insert_of_notMem h0_not,
          Finset.card_image_of_injective _ (ZMod.val_injective _), add_comm]
      rw [hsplit, Finset.card_insert_of_notMem hnot_mem]
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (hdim_rm.trans (hcard_range.trans hdim_grm.symm))).symm

/-- Every Generalized Reed-Muller code $R_q(\rho, m)$ with $0 < m$ and $\rho < m(q - 1)$
over a finite field $F$ with $|F| = q$ and field $E$ with $|E| = q^m$ is an affine-invariant
code. -/
theorem isAffineInvariantCode_grmCode [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {m : ℕ} (hm : 0 < m) [NeZero (Fintype.card F ^ m - 1)] {α : E}
    (hα : IsPrimitiveRoot α (Fintype.card F ^ m - 1))
    (hcard : Fintype.card E = (Fintype.card F ^ m - 1) + 1)
    {ρ : ℕ} (hρ : ρ < m * (Fintype.card F - 1)) :
    IsAffineInvariantCode (fieldExpEnum (Fintype.card F ^ m - 1) hα hcard)
      (grmCode F (Fintype.card F) m ρ α) := by
  have h1 : 1 ≤ Fintype.card F ^ m := Nat.one_le_pow m _ Fintype.card_pos
  have hcardE : Fintype.card E = Fintype.card F ^ m := by omega
  have hfin : Module.finrank F E = m := by
    have hpow : Fintype.card F ^ Module.finrank F E = Fintype.card F ^ m := by
      rw [← Module.card_eq_pow_finrank (K := F) (V := E), hcardE]
    exact Nat.pow_right_injective Fintype.one_lt_card hpow
  let b : Module.Basis (Fin m) F E := Module.finBasisOfFinrankEq F E hfin
  let enumG : Option (ZMod (Fintype.card F ^ m - 1)) ≃ E :=
    fieldExpEnum (Fintype.card F ^ m - 1) hα hcard
  let eE : E ≃ (Fin m → F) := b.equivFun.toEquiv
  have hRM := grmCode_eq_reindex_reedMullerCode hm b hα hcard ρ
  rw [isAffineInvariantCode_iff]
  refine ⟨isExtendedCyclicCode_grmCode hρ hα.pow_eq_one, fun a b₀ ↦ ?_⟩
  rw [TauCeti.mem_permutationAut]
  refine ⟨TauCeti.funCongrLeft_mem_permutationGroup _, ?_⟩
  change (grmCode F (Fintype.card F) m ρ α).map
      (LinearEquiv.funCongrLeft F F (affineCoordPerm enumG a b₀).symm).toLinearMap =
    grmCode F (Fintype.card F) m ρ α
  have hmap_le : ∀ (u : Eˣ) (v : E),
      (grmCode F (Fintype.card F) m ρ α).map
          (LinearEquiv.funCongrLeft F F (affineCoordPerm enumG u v).symm).toLinearMap ≤
        grmCode F (Fintype.card F) m ρ α := by
    intro u v
    rintro _ ⟨c, hc, rfl⟩
    rw [hRM] at hc ⊢
    simp only [SetLike.mem_coe, TauCeti.mem_reindex] at hc ⊢
    obtain ⟨f, hf, hfc⟩ := hc
    have hfc' : c = f ∘ (enumG.trans eE) := (funext hfc).symm
    let mulU : E ≃ₗ[F] E :=
      { toFun := fun x ↦ (↑u⁻¹ : E) * x
        invFun := fun y ↦ (u : E) * y
        left_inv := fun x ↦ by simp
        right_inv := fun y ↦ by simp
        map_add' := fun x y ↦ mul_add _ _ _
        map_smul' := fun r x ↦ by simp [Algebra.smul_def, mul_left_comm] }
    let mulUInv : (Fin m → F) ≃ₗ[F] (Fin m → F) := (b.equivFun.symm.trans mulU).trans b.equivFun
    let M : Matrix (Fin m) (Fin m) F := Matrix.transpose (LinearMap.toMatrix' mulUInv.toLinearMap)
    let M' : Matrix (Fin m) (Fin m) F :=
      Matrix.transpose (LinearMap.toMatrix' mulUInv.symm.toLinearMap)
    have hMM' : M * M' = 1 := by
      dsimp only [M, M']
      rw [← Matrix.transpose_mul, ← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe,
        LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id,
        Matrix.transpose_one]
    have hM'M : M' * M = 1 := by
      dsimp only [M, M']
      rw [← Matrix.transpose_mul, ← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe,
        LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id,
        Matrix.transpose_one]
    let A : GL (Fin m) F := ⟨M, M', hMM', hM'M⟩
    let tVec : Fin m → F := b.equivFun (-(↑u⁻¹ : E) * v)
    let σ : TauCeti.affineGeneralLinearGroup m F := TauCeti.aglOfBlock A tVec
    refine ⟨TauCeti.aglFuncRep F m σ f, TauCeti.aglFuncRep_mem_reedMullerCode F σ hf, fun j ↦ ?_⟩
    rw [TauCeti.aglFuncRep_apply, TauCeti.aglActVec_ofBlock]
    change f (Matrix.vecMul (eE (enumG j)) M + tVec) =
      c ((affineCoordPerm enumG u v).symm j)
    have hmulVec : Matrix.vecMul (eE (enumG j)) M = mulUInv (eE (enumG j)) := by
      rw [← Matrix.mulVec_transpose]
      dsimp only [M]
      rw [Matrix.transpose_transpose]
      change Matrix.mulVecLin (LinearMap.toMatrix' mulUInv.toLinearMap) (eE (enumG j)) = _
      rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
      rfl
    rw [hmulVec, hfc']
    dsimp only [Function.comp_apply, Equiv.trans_apply]
    congr 1
    have hmul_val : mulUInv (eE (enumG j)) = b.equivFun ((↑u⁻¹ : E) * enumG j) := by
      dsimp only [mulUInv, mulU, eE]
      simp
    rw [hmul_val, show tVec = b.equivFun (-(↑u⁻¹ : E) * v) from rfl, ← b.equivFun.map_add]
    have hperm_symm : enumG ((affineCoordPerm enumG u v).symm j) = (↑u⁻¹ : E) * (enumG j - v) := by
      rw [affineCoordPerm_def]
      change enumG (enumG.symm ((affineEquivRing u v).symm (enumG j))) = _
      simp [affineEquivRing_symm_apply]
    rw [hperm_symm]
    change b.equivFun ((↑u⁻¹ : E) * enumG j + -(↑u⁻¹ : E) * v) =
      b.equivFun ((↑u⁻¹ : E) * (enumG j - v))
    congr 1
    ring
  refine le_antisymm (hmap_le a b₀) ?_
  intro y hy
  refine ⟨(LinearEquiv.funCongrLeft F F (affineCoordPerm enumG a b₀).symm).symm y,
    ?_, LinearEquiv.apply_symm_apply _ y⟩
  have hsymm :
      ((LinearEquiv.funCongrLeft F F (affineCoordPerm enumG a b₀).symm).symm y :
        Option (ZMod (Fintype.card F ^ m - 1)) → F) =
        LinearEquiv.funCongrLeft F F
          (affineCoordPerm enumG a⁻¹ (-(↑a⁻¹ : E) * b₀)).symm y := by
    ext j
    change y ((affineCoordPerm enumG a b₀) j) =
      y ((affineCoordPerm enumG a⁻¹ (-(↑a⁻¹ : E) * b₀)).symm j)
    congr 1
    apply enumG.injective
    rw [affineCoordPerm_apply, affineCoordPerm_def]
    simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      affineEquivRing_symm_apply, inv_inv]
    rw [neg_mul, sub_neg_eq_add, mul_add, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mul]
  simp only [SetLike.mem_coe]
  rw [hsymm]
  exact hmap_le a⁻¹ (-(↑a⁻¹ : E) * b₀) ⟨y, hy, rfl⟩

end ReedMullerBridge

end Papers.arxiv_2401_16911
