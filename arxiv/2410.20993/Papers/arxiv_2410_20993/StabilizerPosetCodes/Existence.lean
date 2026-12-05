module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahir Bilen Can, "MDS Stabilizer Poset
   Codes", arXiv:2410.20993 (v1), https://arxiv.org/abs/2410.20993v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20993.StabilizerPosetCodes.BoundsAndMDS

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence of MDS Stabilizer Poset Codes and Concrete Witnesses

Formalization of Section 7 of Mahir Bilen Can, *"MDS Stabilizer Poset Codes"*
(`arXiv:2410.20993v1`), together with explicit counterexamples and concrete code constructions
under standard Lean axioms:

- **Lifting isotropic additive codes**:
  `exists_stabilizerSubgroup_of_symplecticCode_le_symplecticDual` lifts any self-orthogonal
  additive code `C₀ ≤ C₀^{⊥_s}` (with vanishing `ZMod 2`-symplectic trace when `p = 2`) to a
  stabilizer subgroup `S ≤ Matrix.quditErrorGroup α β J` with `Matrix.symplecticCode hαβ S = C₀`
  and `QuantumInformation.stabilizerSubmodule α β S ≠ ⊥`.
- **Repaired existence theorem (Theorem `intro:T4`)**:
  `exists_mdsStabilizerPosetCode_of_traceAlternatingDual_lt` (and its Hermitian-dual and
  isotropic-dual forms `exists_mdsStabilizerPosetCode_of_galoisDual_lt`,
  `exists_mdsStabilizerPosetCode_of_lt_traceAlternatingDual`) constructs a partial order `P` and
  a `P`-pure MDS stabilizer `P`-code of dimension `q ^ (2 * k - n)` and minimum `P`-weight
  `n - k + 1` from an `E`-linear code `D` of dimension `k` satisfying `D^{⊥_a} < D`.
- Explicit counterexamples and concrete witnesses appear in `StabilizerPosetCodes.Witnesses`.

## Source correspondence

* `smds.tex` (`arXiv:2410.20993v1`):
  * Section 1 and Section 7 (lines 236–239 and 1162–1192, Theorem  and closing
    Hermitian-duality remark): isotropic stabilizer lifting
    (`exists_stabilizerSubgroup_of_symplecticCode_le_symplecticDual`) and MDS stabilizer `P`-code
    existence (`exists_mdsStabilizerPosetCode_of_traceAlternatingDual_lt`,
    `exists_mdsStabilizerPosetCode_of_galoisDual_lt`,
    `exists_mdsStabilizerPosetCode_of_lt_traceAlternatingDual`).

## Formalization Notes

* In Theorem  (lines 236–239 and 1162–1184), `D^{⊥_a} ⊆ D` forces `2 * k ≥ n`,
  so the stabilizer dimension under `D^{⊥_a} < D` is `q ^ (2 * k - n)` instead of `q ^ (n - 2 * k)`,
  strict containment `<` is required for `K > 1`, the poset `P` must be chosen via a linear
  extension separating a minimum-weight coset in `D \ D^{⊥_a}` to ensure `P`-purity, and in
  characteristic `p = 2` the central `-I` obstruction requires vanishing `ZMod 2`-symplectic
  self-trace on `D^{⊥_a}` (see `intro_T4_counterexample` in `Witnesses.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2410_20993

open PaperLib

/-! ### 5. Existence Theorem and Concrete Witnesses -/

section ExistenceHelpers

private lemma quditSymplecticTrace_nsmul_right {p : ℕ} [Fact p.Prime] {F J : Type*}
    [Field F] [Algebra (ZMod p) F] [Fintype J] (a b : J → F) (m : ℕ) :
    Matrix.quditSymplecticTrace p a (m • b) = (m : ZMod p) * Matrix.quditSymplecticTrace p a b := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, Matrix.quditSymplecticTrace_add_right, ih]
    push_cast; ring

private lemma nat_succ_mul_self_div_two (m : ℕ) :
    (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
  cases m with
  | zero => simp
  | succ k =>
    rw [show (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
      Nat.add_mul_div_left _ _ (by decide)]
    simp

private lemma quditPauli_pow {p : ℕ} [Fact p.Prime] {F I J : Type*}
    [Field F] [Finite F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) (a b : J → F) (m : ℕ) :
    Matrix.quditPauli α β a b ^ m =
      WeylHeisenberg.rootOfUnity
        (((m * (m - 1) / 2 : ℕ) : ZMod p) * Matrix.quditSymplecticTrace p a b) •
        Matrix.quditPauli α β (m • a) (m • b) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, smul_mul_assoc, Matrix.quditPauli_mul hαβ, smul_smul,
      ← WeylHeisenberg.rootOfUnity_add, quditSymplecticTrace_nsmul_right, Nat.add_sub_cancel,
      nat_succ_mul_self_div_two, succ_nsmul, succ_nsmul]
    congr 2
    push_cast; ring

private lemma quditPauli_pow_prime_eq_one {p : ℕ} [Fact p.Prime] {F I J : Type*}
    [Field F] [Finite F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) (a b : J → F)
    (hp : p ≠ 2 ∨ Matrix.quditSymplecticTrace p a b = 0) :
    Matrix.quditPauli α β a b ^ p = 1 := by
  rw [quditPauli_pow hαβ a b p]
  have hchar : (p : F) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) F) p, ZMod.natCast_self, map_zero]
  have hpa : p • a = 0 := by ext j; simp [hchar]
  have hpb : p • b = 0 := by ext j; simp [hchar]
  have hphase : (((p * (p - 1) / 2 : ℕ) : ZMod p) * Matrix.quditSymplecticTrace p a b) = 0 := by
    rcases hp with hp2 | htr
    · have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
      obtain ⟨k, rfl⟩ := hodd
      rw [Nat.add_sub_cancel, show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring,
        Nat.mul_div_right _ (by decide : 0 < 2)]
      simp
    · rw [htr, mul_zero]
  rw [hpa, hpb, hphase, WeylHeisenberg.rootOfUnity_zero, one_smul, Matrix.quditPauli_zero_zero]

private lemma pow_zmod_val_mul {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (x : G) (hx : x ^ p = 1) (a b : ZMod p) :
    x ^ a.val * x ^ b.val = x ^ (a + b).val := by
  rw [← pow_add, ← Nat.mod_add_div (a.val + b.val) p, ZMod.val_add, pow_add, pow_mul, hx,
    one_pow, mul_one]

private def finProd {G : Type*} [Monoid G] : ∀ {r : ℕ}, (Fin r → G) → G
  | 0, _ => 1
  | _ + 1, f => f 0 * finProd (fun i ↦ f i.succ)

private lemma finProd_one {G : Type*} [Monoid G] :
    ∀ {r : ℕ}, finProd (fun _ : Fin r ↦ (1 : G)) = 1
  | 0 => rfl
  | r + 1 => by simp [finProd, finProd_one (r := r)]

private lemma finProd_single_pow {G : Type*} [Monoid G] :
    ∀ {r : ℕ} (k : Fin r) (x : G),
      finProd (fun j : Fin r ↦ x ^ (if j = k then 1 else 0)) = x
  | 0, k, _ => k.elim0
  | r + 1, k, x => by
    refine Fin.cases ?_ ?_ k
    · simp [finProd, Fin.succ_ne_zero, finProd_one]
    · intro k'
      rw [finProd]
      split_ifs with h
      · exact absurd h.symm (Fin.succ_ne_zero k')
      · simp only [pow_zero, one_mul]
        simpa [Fin.succ_inj] using finProd_single_pow k' x

private lemma finProd_mem {G : Type*} [Group G] (S : Subgroup G) :
    ∀ {r : ℕ} (f : Fin r → G), (∀ k, f k ∈ S) → finProd f ∈ S := by
  intro r
  induction r with
  | zero => intro _ _; exact S.one_mem
  | succ _ ih => intro f hf; exact S.mul_mem (hf 0) (ih _ fun i ↦ hf i.succ)

private lemma commute_finProd_left {G : Type*} [Monoid G] (y : G) :
    ∀ {r : ℕ} (f : Fin r → G), (∀ k, Commute (f k) y) → Commute (finProd f) y := by
  intro r
  induction r with
  | zero => intro _ _; exact Commute.one_left y
  | succ _ ih => intro f hf; exact (hf 0).mul_left (ih _ fun i ↦ hf i.succ)

private lemma finProd_mul_comm {G : Type*} [Monoid G] :
    ∀ {r : ℕ} (f h : Fin r → G),
      (∀ j k, Commute (f j) (h k)) → finProd f * finProd h = finProd (fun k ↦ f k * h k) := by
  intro r
  induction r with
  | zero => intro _ _ _; exact one_mul 1
  | succ _ ih =>
    intro f h hcomm
    have hcomm_tail : Commute (finProd (fun i ↦ f i.succ)) (h 0) :=
      commute_finProd_left (h 0) _ (fun i ↦ hcomm i.succ 0)
    calc (f 0 * finProd (fun i ↦ f i.succ)) * (h 0 * finProd (fun i ↦ h i.succ))
        = f 0 * (finProd (fun i ↦ f i.succ) * h 0) * finProd (fun i ↦ h i.succ) := by
          simp only [mul_assoc]
      _ = f 0 * (h 0 * finProd (fun i ↦ f i.succ)) * finProd (fun i ↦ h i.succ) := by
          rw [hcomm_tail.eq]
      _ = (f 0 * h 0) * (finProd (fun i ↦ f i.succ) * finProd (fun i ↦ h i.succ)) := by
          simp only [mul_assoc]
      _ = (f 0 * h 0) * finProd (fun i ↦ f i.succ * h i.succ) := by
          rw [ih _ _ (fun j k ↦ hcomm j.succ k.succ)]

private lemma finProd_pow_zmod_val_mul {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] {r : ℕ}
    (g : Fin r → G) (hcomm : ∀ j k, Commute (g j) (g k)) (hpow : ∀ k, g k ^ p = 1)
    (c d : Fin r → ZMod p) :
    finProd (fun k ↦ g k ^ (c k).val) * finProd (fun k ↦ g k ^ (d k).val) =
      finProd (fun k ↦ g k ^ (c k + d k).val) := by
  rw [finProd_mul_comm _ _ (fun j k ↦ (hcomm j k).pow_pow (c j).val (d k).val)]
  congr 1; ext k
  exact pow_zmod_val_mul (g k) (hpow k) (c k) (d k)

private lemma toSymplecticFun_pow {p : ℕ} [Fact p.Prime] {F I J : Type*}
    [Field F] [Finite F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) (x : Matrix.quditErrorGroup α β J) (m : ℕ) :
    Matrix.quditErrorGroup.toSymplecticFun hαβ (x ^ m) =
      m • Matrix.quditErrorGroup.toSymplecticFun hαβ x := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.quditErrorGroup.toSymplecticFun_mul hαβ, ih, succ_nsmul]

private lemma toSymplecticFun_finProd {p : ℕ} [Fact p.Prime] {F I J : Type*}
    [Field F] [Finite F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) :
    ∀ {r : ℕ} (f : Fin r → Matrix.quditErrorGroup α β J),
      Matrix.quditErrorGroup.toSymplecticFun hαβ (finProd f) =
        ∑ k : Fin r, Matrix.quditErrorGroup.toSymplecticFun hαβ (f k)
  | 0, _ => by simp [finProd]
  | _ + 1, f => by
    rw [finProd, Matrix.quditErrorGroup.toSymplecticFun_mul hαβ,
      toSymplecticFun_finProd hαβ (fun i ↦ f i.succ), Fin.sum_univ_succ]

end ExistenceHelpers

section LiftingIsotropic
variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {α β : Module.Basis I (ZMod p) F}

/-- Lifting isotropic additive codes to stabilizer subgroups: any self-orthogonal additive code
`C₀ ≤ C₀.symplecticDual p` (satisfying vanishing `ZMod 2`-symplectic trace when `p = 2`) is
realized as `Matrix.symplecticCode hαβ S` for a subgroup `S ≤ Matrix.quditErrorGroup α β J`
whose joint `+1`-eigenspace `QuantumInformation.stabilizerSubmodule α β S` is nontrivial. -/
theorem exists_stabilizerSubgroup_of_symplecticCode_le_symplecticDual
    (hαβ : FiniteField.IsTraceDualBasis p α β) (C₀ : AddSubgroup ((J → F) × (J → F)))
    (hiso : C₀ ≤ C₀.symplecticDual p)
    (hp : p ≠ 2 ∨ ∀ u ∈ C₀, Matrix.quditSymplecticTrace p u.1 u.2 = 0) :
    ∃ S : Subgroup (Matrix.quditErrorGroup α β J),
      Matrix.symplecticCode hαβ S = C₀ ∧
        QuantumInformation.stabilizerSubmodule α β S ≠ ⊥ := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite (Matrix.quditErrorGroup α β J)
  let M : Submodule (ZMod p) ((J → F) × (J → F)) :=
    { carrier := C₀
      zero_mem' := C₀.zero_mem
      add_mem' := C₀.add_mem
      smul_mem' := fun c x hx ↦ by
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ZMod p) = c := ⟨c.val, ZMod.natCast_zmod_val c⟩
        induction k with
        | zero => simp
        | succ n ih =>
          rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
          exact C₀.add_mem ih hx }
  have _ : Finite M := Subtype.finite
  have _ : Module.Finite (ZMod p) M := Module.Finite.of_finite
  let r := Module.finrank (ZMod p) M
  let b := Module.finBasis (ZMod p) M
  let g : Fin r → Matrix.quditErrorGroup α β J := fun k ↦
    ⟨⟨Matrix.quditPauli α β (b k).1.1 (b k).1.2,
        Matrix.quditPauli_mem_unitaryGroup α β (b k).1.1 (b k).1.2⟩,
      Matrix.quditPauli_unitary_mem_quditErrorGroup α β (b k).1.1 (b k).1.2⟩
  have hsymp_g : ∀ k : Fin r, Matrix.quditErrorGroup.toSymplecticFun hαβ (g k) = (b k).1 :=
    fun k ↦ (Matrix.quditErrorGroup.toSymplecticFun_eq_iff hαβ (g := g k)
      (a := (b k).1.1) (b := (b k).1.2)).mpr ⟨0, by simp [g]⟩
  have hcomm : ∀ j k : Fin r, Commute (g j) (g k) := fun j k ↦ by
    rw [Commute, SemiconjBy, Matrix.quditErrorGroup.mul_comm_iff hαβ, hsymp_g j, hsymp_g k]
    have hk := hiso (b k).2
    rw [AddSubgroup.mem_symplecticDual_iff] at hk
    exact hk (b j).1 (b j).2
  have hpow : ∀ k : Fin r, g k ^ p = 1 := fun k ↦ by
    apply Subtype.ext; apply Subtype.ext
    exact quditPauli_pow_prime_eq_one hαβ _ _ (hp.imp_right (fun h ↦ h (b k).1 (b k).2))
  let S := Subgroup.closure (Set.range g)
  have hmem_S : ∀ x : Matrix.quditErrorGroup α β J,
      x ∈ S ↔ ∃ c : Fin r → ZMod p, x = finProd (fun k ↦ g k ^ (c k).val) := by
    let H : Subgroup (Matrix.quditErrorGroup α β J) :=
      { carrier := {x | ∃ c : Fin r → ZMod p, x = finProd (fun k ↦ g k ^ (c k).val)}
        one_mem' := ⟨0, by simp [finProd_one]⟩
        mul_mem' := by
          rintro x y ⟨c, rfl⟩ ⟨d, rfl⟩
          exact ⟨c + d, finProd_pow_zmod_val_mul g hcomm hpow c d⟩
        inv_mem' := by
          rintro x ⟨c, rfl⟩
          refine ⟨-c, (eq_inv_of_mul_eq_one_left ?_).symm⟩
          rw [finProd_pow_zmod_val_mul g hcomm hpow (-c) c]
          simp [finProd_one] }
    have hle : S ≤ H := by
      rw [Subgroup.closure_le]
      rintro _ ⟨k, rfl⟩
      let s : Fin r → ZMod p := Pi.single k 1
      refine ⟨s, ?_⟩
      have hfn : (fun j : Fin r ↦ g j ^ (s j).val) =
          fun j : Fin r ↦ g k ^ (if j = k then 1 else 0) := by
        ext j; split_ifs with hj
        · subst hj; simp [s, ZMod.val_one]
        · simp [s, Pi.single_eq_of_ne hj]
      rw [hfn, finProd_single_pow k (g k)]
    refine fun x ↦ ⟨fun hx ↦ hle hx, ?_⟩
    rintro ⟨c, rfl⟩
    exact finProd_mem S _ (fun k ↦ Subgroup.pow_mem S (Subgroup.subset_closure ⟨k, rfl⟩) _)
  have hsymp_prod : ∀ c : Fin r → ZMod p,
      Matrix.quditErrorGroup.toSymplecticFun hαβ (finProd (fun k ↦ g k ^ (c k).val)) =
        ∑ k : Fin r, c k • (b k).1 := by
    intro c
    rw [toSymplecticFun_finProd hαβ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [toSymplecticFun_pow hαβ, hsymp_g k]
    change ((c k).val • b k).1 = (c k • b k).1
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have hcode : Matrix.symplecticCode hαβ S = C₀ := by
    ext u
    rw [Matrix.mem_symplecticCode_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨c, rfl⟩ := (hmem_S x).mp hx
      rw [hsymp_prod c]
      exact C₀.sum_mem (fun k _ ↦ (c k • b k).2)
    · intro hu
      let m : M := ⟨u, hu⟩
      let c := b.repr m
      refine ⟨finProd (fun k ↦ g k ^ (c k).val), (hmem_S _).mpr ⟨c, rfl⟩, ?_⟩
      rw [hsymp_prod c]
      have hsum : (∑ k : Fin r, c k • b k).1 = u := congrArg Subtype.val (b.sum_repr m)
      simpa using hsum
  have hinj_S : ∀ x ∈ S, Matrix.quditErrorGroup.toSymplecticFun hαβ x = 0 → x = 1 := by
    intro x hx h0
    obtain ⟨c, rfl⟩ := (hmem_S x).mp hx
    rw [hsymp_prod c] at h0
    have hm0 : (∑ k : Fin r, c k • b k) = 0 := Subtype.ext (by simpa using h0)
    have hc0 : c = 0 := by
      ext k
      exact Fintype.linearIndependent_iff.mp b.linearIndependent c hm0 k
    rw [hc0]
    simp [finProd_one]
  let S_fin : Finset (Matrix.quditErrorGroup α β J) := Finset.univ.filter (· ∈ S)
  let T : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ :=
    ∑ s ∈ S_fin, (s.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)
  have hT_mul : ∀ h ∈ S,
      (h.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) * T = T := by
    intro h hh
    rw [Matrix.mul_sum]
    refine Finset.sum_bij (fun s _ ↦ h * s) (fun s hs ↦ ?_)
      (fun s₁ _ s₂ _ heq ↦ mul_left_cancel heq) (fun s' hs' ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [S_fin, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact S.mul_mem hh hs
    · simp only [S_fin, Finset.mem_filter, Finset.mem_univ, true_and] at hs' ⊢
      exact ⟨h⁻¹ * s', S.mul_mem (S.inv_mem hh) hs', by group⟩
  have hT_trace : T.trace = ((Fintype.card F ^ Fintype.card J : ℕ) : ℂ) := by
    rw [Matrix.trace_sum, Finset.sum_eq_single (1 : Matrix.quditErrorGroup α β J)]
    · simp [Matrix.card_quditIndex_eq α]
    · intro s hs hs1
      have hsS : s ∈ S := (Finset.mem_filter.mp hs).2
      have hsymp0 : Matrix.quditErrorGroup.toSymplecticFun hαβ s ≠ 0 :=
        fun h0 ↦ hs1 (hinj_S s hsS h0)
      obtain ⟨c, a, b', hmat⟩ := (Matrix.mem_quditErrorGroup_iff hαβ).mp s.2
      have hnot : ¬ (a = 0 ∧ b' = 0) := by
        have hsp : Matrix.quditErrorGroup.toSymplecticFun hαβ s = (a, b') :=
          (Matrix.quditErrorGroup.toSymplecticFun_eq_iff hαβ (g := s) (a := a) (b := b')).mpr
            ⟨c, hmat⟩
        rintro ⟨rfl, rfl⟩
        exact hsymp0 hsp
      rw [hmat, Matrix.trace_smul, Matrix.trace_quditPauli]
      simp [hnot]
    · intro h1
      exact (h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.one_mem⟩)).elim
  have hT_ne : T ≠ 0 := fun hT0 ↦ by
    rw [hT0, Matrix.trace_zero] at hT_trace
    exact (Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero)) hT_trace.symm
  obtain ⟨y, x, hyx⟩ : ∃ y x, T y x ≠ 0 := by
    by_contra! hzero
    apply hT_ne; ext y x; exact hzero y x
  let v : EuclideanSpace ℂ (J → I → ZMod p) :=
    WithLp.toLp 2 (fun z : J → I → ZMod p ↦ if z = x then (1 : ℂ) else 0)
  have hTv_ne : T.toEuclideanLin v ≠ 0 := fun h0 ↦ by
    have hcoord := congrArg (fun w : EuclideanSpace ℂ (J → I → ZMod p) ↦ w y) h0
    change (∑ z : J → I → ZMod p, T y z * (if z = x then (1 : ℂ) else 0)) = 0 at hcoord
    exact hyx (by simpa using hcoord)
  have hTv_mem : T.toEuclideanLin v ∈ QuantumInformation.stabilizerSubmodule α β S := by
    rw [QuantumInformation.mem_stabilizerSubmodule_iff]
    intro h hh
    change (Matrix.toLpLin 2 2 (h.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ))
        ((Matrix.toLpLin 2 2 T) v) =
      (Matrix.toLpLin 2 2 T) v
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hT_mul h hh]
  exact ⟨S, hcode, (Submodule.ne_bot_iff _).mpr ⟨T.toEuclideanLin v, hTv_mem, hTv_ne⟩⟩

end LiftingIsotropic

section ExistenceTheorems
variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {α β : Module.Basis I (ZMod p) F}

/-- **Existence of `P`-pure MDS stabilizer poset codes (trace-alternating dual form)**: if
`D ≤ J → E` is an `E`-linear code of dimension `k` with `D^{⊥_a} < D` (and vanishing
`ZMod 2`-symplectic trace on `ψ⁻¹(D^{⊥_a})` when `p = 2`), then there exist a partial order `P`
on `J` and a `P`-pure MDS stabilizer `P`-code `Q(S)` satisfying `1 < finrank ℂ Q(S)`,
`finrank ℂ Q(S) = q ^ (2 * k - n)`, and `quantumPosetMinDist hαβ P Q(S) = n - k + 1`. -/
theorem exists_mdsStabilizerPosetCode_of_traceAlternatingDual_lt
    (hαβ : FiniteField.IsTraceDualBasis p α β) {E : Type*} [Field E] [Finite E] [Algebra F E]
    (hEF : Module.finrank F E = 2) {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    (D : Submodule E (J → E))
    (hdual : AddSubgroup.traceAlternatingDual p F E hEF hγ D.toAddSubgroup < D.toAddSubgroup)
    (hp : p ≠ 2 ∨ ∀ v ∈ AddSubgroup.traceAlternatingDual p F E hEF hγ D.toAddSubgroup,
      Matrix.quditSymplecticTrace p
        ((QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).symm v).1
        ((QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).symm v).2 = 0) :
    ∃ (P : PartialOrder J) (S : Subgroup (Matrix.quditErrorGroup α β J)),
      IsPosetPure hαβ P S ∧
        IsMDSStabilizerPosetCode hαβ P S ∧
        1 < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S) ∧
        Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S) =
          (Fintype.card F) ^ (2 * Module.finrank E D - Fintype.card J) ∧
        quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S) =
          Fintype.card J - Module.finrank E D + 1 := by
  classical
  let _ := Fintype.ofFinite E
  let ψ := QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J
  let σ := (FiniteField.quadraticFrobenius F E).toRingEquiv
  have hσ : Function.Involutive σ := FiniteField.quadraticFrobenius_involutive F E hEF
  let D_herm := σ.galoisDual D
  have hD_herm_add : D_herm.toAddSubgroup =
      AddSubgroup.traceAlternatingDual p F E hEF hγ D.toAddSubgroup :=
    FiniteField.toAddSubgroup_galoisDual_eq_traceAlternatingDual p F E hEF hγ D
  have hlt : D_herm < D := by
    rw [← SetLike.coe_ssubset_coe]
    change (D_herm.toAddSubgroup : Set (J → E)) ⊂ (D.toAddSubgroup : Set (J → E))
    rw [hD_herm_add]
    exact hdual
  let C₀ : AddSubgroup ((J → F) × (J → F)) :=
    (AddSubgroup.traceAlternatingDual p F E hEF hγ D.toAddSubgroup).comap
      ψ.toAddEquiv.toAddMonoidHom
  have hC₀_iso : C₀ ≤ C₀.symplecticDual p := by
    intro u hu
    rw [AddSubgroup.mem_symplecticDual_iff]
    intro v hv
    have hu' : ψ u ∈ AddSubgroup.traceAlternatingDual p F E hEF hγ D.toAddSubgroup := hu
    have hv' : ψ v ∈ D.toAddSubgroup := hdual.le hv
    rw [AddSubgroup.mem_traceAlternatingDual_iff] at hu'
    have htr := hu' (ψ v) hv'
    rw [FiniteField.traceAlternatingForm_eq_neg_traceSymplecticForm] at htr
    exact neg_eq_zero.mp htr
  have hpC₀ : p ≠ 2 ∨ ∀ u ∈ C₀, Matrix.quditSymplecticTrace p u.1 u.2 = 0 := by
    rcases hp with hp2 | htr
    · exact Or.inl hp2
    · right
      intro u hu
      have h1 := htr (ψ u) hu
      rwa [ψ.symm_apply_apply] at h1
  obtain ⟨S, hcode, hS_ne⟩ := exists_stabilizerSubgroup_of_symplecticCode_le_symplecticDual
    hαβ C₀ hC₀_iso hpC₀
  have hC₀_map : C₀.map ψ.toAddEquiv.toAddMonoidHom =
      AddSubgroup.traceAlternatingDual p F E hEF hγ D.toAddSubgroup := by
    ext v
    simp only [C₀, AddSubgroup.mem_map, AddSubgroup.mem_comap, LinearEquiv.coe_toAddEquiv,
      AddEquiv.coe_toAddMonoidHom]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hv
      refine ⟨ψ.symm v, ?_, ψ.apply_symm_apply v⟩
      change ψ (ψ.symm v) ∈ AddSubgroup.traceAlternatingDual p F E hEF hγ D.toAddSubgroup
      rwa [ψ.apply_symm_apply]
  have hD_map_dual : AddSubgroup.traceAlternatingDual p F E hEF hγ
      (C₀.map ψ.toAddEquiv.toAddMonoidHom) = D.toAddSubgroup := by
    rw [hC₀_map, ← hD_herm_add,
      ← FiniteField.toAddSubgroup_galoisDual_eq_traceAlternatingDual p F E hEF hγ D_herm,
      RingEquiv.galoisDual_galoisDual σ hσ D]
  let _ := Fintype.ofFinite D_herm
  have hfin_add : Module.finrank E D + Module.finrank E D_herm = Fintype.card J :=
    RingEquiv.finrank_add_finrank_galoisDual σ D
  have hfin_lt : Module.finrank E D_herm < Module.finrank E D :=
    Submodule.finrank_lt_finrank_of_lt hlt
  let n := Fintype.card J
  let k := Module.finrank E D
  have hk_gt : n < 2 * k := by omega
  have hk_le : k ≤ n := by omega
  obtain ⟨P, hMDS_D, v₀, ⟨hv₀D, hv₀_not_dual⟩, hv₀_wt⟩ :=
    PosetCode.exists_partialOrder_isMDSPosetCode_and_mem_sdiff hlt
  have hD_nt : (D : Set (J → E)).Nontrivial := by
    have h0 : (0 : J → E) ∈ D := D.zero_mem
    have hne : v₀ ≠ 0 := fun h ↦ hv₀_not_dual (h ▸ D_herm.zero_mem)
    exact ⟨v₀, hv₀D, 0, h0, hne⟩
  have hd_D_eq : PosetCode.posetMinDist P (D : Set (J → E)) = n - k + 1 := by
    have hmul := (PosetCode.isMDSPosetCode_iff_of_nontrivial P hD_nt).mp hMDS_D
    have hcard_D : Nat.card (D : Set (J → E)) = (Fintype.card E) ^ k := by
      change Nat.card D = (Fintype.card E) ^ k
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := E) (V := D)]
    rw [hcard_D, Nat.card_eq_fintype_card] at hmul
    have hexp := Nat.pow_right_injective Fintype.one_lt_card hmul
    have hd_pos : 1 ≤ PosetCode.posetMinDist P (D : Set (J → E)) :=
      PosetCode.posetMinDist_pos_of_nonempty P ⟨0, D.zero_mem⟩
    have hd_le : PosetCode.posetMinDist P (D : Set (J → E)) ≤ n - k + 1 := by
      have hdist : PosetCode.posetDist P v₀ 0 = n - k + 1 := by
        rw [PosetCode.posetDist_def, sub_zero, hv₀_wt]
      rw [← hdist]
      exact PosetCode.posetMinDist_le P hv₀D D.zero_mem (fun h ↦ hv₀_not_dual (h ▸ D_herm.zero_mem))
    omega
  have hS_dual_eq : ((Matrix.symplecticCode hαβ S).symplecticDual p :
      Set ((J → F) × (J → F))) = ψ.symm '' (D : Set (J → E)) := by
    ext u
    have hdual_mem : u ∈ (Matrix.symplecticCode hαβ S).symplecticDual p ↔
        ψ u ∈ AddSubgroup.traceAlternatingDual p F E hEF hγ
          ((Matrix.symplecticCode hαβ S).map ψ.toAddEquiv.toAddMonoidHom) := by
      rw [AddSubgroup.symplecticDual_eq_comap_traceAlternatingDual p F E hEF hγ]
      rfl
    rw [SetLike.mem_coe, hdual_mem, hcode, hD_map_dual]
    constructor
    · intro hu
      exact ⟨ψ u, hu, ψ.symm_apply_apply u⟩
    · rintro ⟨v, hv, huv⟩
      have hvu : ψ u = v := by
        calc ψ u = ψ (ψ.symm v) := by rw [huv]
          _ = v := ψ.apply_symm_apply v
      change ψ u ∈ D
      rw [hvu]
      exact hv
  obtain ⟨u₀, rfl⟩ : ∃ u₀, ψ u₀ = v₀ := ⟨ψ.symm v₀, ψ.apply_symm_apply v₀⟩
  have hu₀_mem : u₀ ∈ ((Matrix.symplecticCode hαβ S).symplecticDual p :
        Set ((J → F) × (J → F))) \
      (Matrix.symplecticCode hαβ S : Set ((J → F) × (J → F))) := by
    refine ⟨?_, ?_⟩
    · rw [hS_dual_eq]; exact ⟨ψ u₀, hv₀D, ψ.symm_apply_apply u₀⟩
    · rw [SetLike.mem_coe, hcode, AddSubgroup.mem_comap]
      intro hu
      apply hv₀_not_dual
      change ψ u₀ ∈ D_herm.toAddSubgroup
      rw [hD_herm_add]
      exact hu
  have hu₀_wt : QuantumInformation.symplecticPosetWeight P u₀ = n - k + 1 := by
    rw [← QuantumInformation.posetWeight_symplecticToQuadraticEquiv F E hEF hγ P u₀]
    exact hv₀_wt
  have hle_wt : ∀ u : (J → F) × (J → F),
      u ∈ ((Matrix.symplecticCode hαβ S).symplecticDual p : Set ((J → F) × (J → F))) \
        (Matrix.symplecticCode hαβ S : Set ((J → F) × (J → F))) →
      n - k + 1 ≤ QuantumInformation.symplecticPosetWeight P u := by
    intro u ⟨hu_dual, hu_not_C⟩
    rw [← QuantumInformation.posetWeight_symplecticToQuadraticEquiv F E hEF hγ P u, ← hd_D_eq]
    rw [hS_dual_eq] at hu_dual
    obtain ⟨v, hvD, huv⟩ := hu_dual
    have hv_eq : ψ u = v := by
      calc ψ u = ψ (ψ.symm v) := by rw [huv]
        _ = v := ψ.apply_symm_apply v
    subst hv_eq
    have hv_ne : ψ u ≠ 0 := by
      intro h0
      apply hu_not_C
      rw [SetLike.mem_coe, hcode, AddSubgroup.mem_comap]
      change ψ u ∈ AddSubgroup.traceAlternatingDual p F E hEF hγ D.toAddSubgroup
      rw [← hD_herm_add, h0]
      exact D_herm.zero_mem
    have hdist : PosetCode.posetDist P (ψ u) 0 = PosetCode.posetWeight P (ψ u) := by
      rw [PosetCode.posetDist_def, sub_zero]
    rw [← hdist]
    exact PosetCode.posetMinDist_le P hvD D.zero_mem hv_ne
  have hdQ_eq : quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S) =
      n - k + 1 := by
    apply quantumPosetMinDist_eq_of_hasQuantumPosetMinDist
    rw [hasQuantumPosetMinDist_transfer hαβ hS_ne]
    exact ⟨hle_wt, u₀, hu₀_mem, hu₀_wt⟩
  have hcard_E : Fintype.card E = (Fintype.card F) ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := E), hEF]
  have hcard_C₀ : Nat.card C₀ = (Fintype.card F) ^ (2 * (n - k)) := by
    have h1 : Nat.card C₀ = Nat.card (C₀.map ψ.toAddEquiv.toAddMonoidHom) :=
      (natCard_map_symplecticToQuadraticEquiv hEF hγ C₀).symm
    rw [h1, hC₀_map, ← hD_herm_add]
    have hcard := Module.card_eq_pow_finrank (K := E) (V := D_herm)
    have hfin_herm : Module.finrank E D_herm = n - k := by omega
    rw [Nat.card_eq_fintype_card]
    change Fintype.card D_herm = _
    rw [hcard, hfin_herm, hcard_E, ← pow_mul]
  have hfin_Q : Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S) =
      (Fintype.card F) ^ (2 * k - n) := by
    have hmul := QuantumInformation.finrank_stabilizerSubmodule_mul_natCard_eq hS_ne
    rw [← QuantumInformation.natCard_symplecticCode_eq hαβ hS_ne, hcode, hcard_C₀] at hmul
    have hq_pos : 0 < Fintype.card F := Fintype.card_pos
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hq_pos (2 * (n - k)))
    rw [hmul, ← pow_add]
    congr 1
    omega
  have hK_gt : 1 < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S) := by
    rw [hfin_Q]
    exact one_lt_pow₀ Fintype.one_lt_card (by omega)
  have hpure : IsPosetPure hαβ P S := by
    rw [isPosetPure_stabilizer_iff_eq_dual hαβ hEF hγ hK_gt P,
      posetMinDist_traceAlternatingDual_map_eq, hS_dual_eq]
    have himg : ψ '' (ψ.symm '' (D : Set (J → E))) = (D : Set (J → E)) := by
      ext v
      simp only [Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨u, ⟨w, hw, huw⟩, huv⟩
        rw [← huv, ← huw, ψ.apply_symm_apply]
        exact hw
      · intro hv
        exact ⟨ψ.symm v, ⟨v, hv, rfl⟩, ψ.apply_symm_apply v⟩
    rw [← QuantumInformation.posetMinDist_image_symplecticToQuadraticEquiv F E hEF hγ P,
      himg, hdQ_eq, hd_D_eq]
  have hmds : IsMDSStabilizerPosetCode hαβ P S := by
    rw [isMDSStabilizerPosetCode_def, hfin_Q, hdQ_eq, ← pow_add]
    congr 1
    omega
  exact ⟨P, S, hpure, hmds, hK_gt, hfin_Q, hdQ_eq⟩

/-- **Existence of `P`-pure MDS stabilizer poset codes (Hermitian Galois-dual form `D^{⊥_h} < D`)**:
for an `E`-linear code `D ≤ J → E` of dimension `k` with
`(quadraticFrobenius F E).galoisDual D < D` (and vanishing `ZMod 2`-symplectic trace on
`ψ⁻¹(D^{⊥_h})` when `p = 2`), there exist a partial order `P` on `J` and a `P`-pure MDS stabilizer
`P`-code `Q(S)` satisfying `1 < finrank ℂ Q(S)`, `finrank ℂ Q(S) = q ^ (2 * k - n)`, and
`quantumPosetMinDist hαβ P Q(S) = n - k + 1`. -/
theorem exists_mdsStabilizerPosetCode_of_galoisDual_lt
    (hαβ : FiniteField.IsTraceDualBasis p α β) {E : Type*} [Field E] [Finite E] [Algebra F E]
    (hEF : Module.finrank F E = 2) {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    (D : Submodule E (J → E))
    (hdual : (FiniteField.quadraticFrobenius F E).toRingEquiv.galoisDual D < D)
    (hp : p ≠ 2 ∨ ∀ v ∈ (FiniteField.quadraticFrobenius F E).toRingEquiv.galoisDual D,
      Matrix.quditSymplecticTrace p
        ((QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).symm v).1
        ((QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).symm v).2 = 0) :
    ∃ (P : PartialOrder J) (S : Subgroup (Matrix.quditErrorGroup α β J)),
      IsPosetPure hαβ P S ∧
        IsMDSStabilizerPosetCode hαβ P S ∧
        1 < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S) ∧
        Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S) =
          (Fintype.card F) ^ (2 * Module.finrank E D - Fintype.card J) ∧
        quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S) =
          Fintype.card J - Module.finrank E D + 1 := by
  have heq : (RingEquiv.galoisDual (FiniteField.quadraticFrobenius F E).toRingEquiv D :
      Set (J → E)) =
      (AddSubgroup.traceAlternatingDual p F E hEF hγ D.toAddSubgroup : Set (J → E)) :=
    FiniteField.coe_galoisDual_eq_traceAlternatingDual p F E hEF hγ D
  have hdual_add : AddSubgroup.traceAlternatingDual p F E hEF hγ D.toAddSubgroup <
      D.toAddSubgroup := by
    rw [← SetLike.coe_ssubset_coe] at hdual ⊢
    change ((FiniteField.quadraticFrobenius F E).toRingEquiv.galoisDual D : Set (J → E)) ⊂
      (D : Set (J → E)) at hdual
    rw [heq] at hdual
    exact hdual
  have hp' : p ≠ 2 ∨ ∀ v ∈ AddSubgroup.traceAlternatingDual p F E hEF hγ D.toAddSubgroup,
      Matrix.quditSymplecticTrace p
        ((QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).symm v).1
        ((QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).symm v).2 = 0 := by
    rcases hp with hp2 | htr
    · exact Or.inl hp2
    · right
      intro v hv
      have hv' : v ∈ (FiniteField.quadraticFrobenius F E).toRingEquiv.galoisDual D := by
        rw [← SetLike.mem_coe, heq, SetLike.mem_coe]
        exact hv
      exact htr v hv'
  exact exists_mdsStabilizerPosetCode_of_traceAlternatingDual_lt hαβ hEF hγ D hdual_add hp'

/-- **Existence of `P`-pure MDS stabilizer poset codes (self-orthogonal dual form
`D₀ < D₀^{⊥_a}`)**: given an isotropic `E`-linear code `D₀ < D₀^{⊥_a}` of dimension `k₀` (with
vanishing `ZMod 2`-symplectic trace on `ψ⁻¹(D₀)` when `p = 2`), there exist a partial order `P`
on `J` and a `P`-pure MDS stabilizer `P`-code `Q(S)` satisfying `1 < finrank ℂ Q(S)`,
`finrank ℂ Q(S) = q ^ (n - 2 * k₀)`, and `quantumPosetMinDist hαβ P Q(S) = k₀ + 1`. -/
theorem exists_mdsStabilizerPosetCode_of_lt_traceAlternatingDual
    (hαβ : FiniteField.IsTraceDualBasis p α β) {E : Type*} [Field E] [Finite E] [Algebra F E]
    (hEF : Module.finrank F E = 2) {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    (D₀ : Submodule E (J → E))
    (hiso : D₀.toAddSubgroup < AddSubgroup.traceAlternatingDual p F E hEF hγ D₀.toAddSubgroup)
    (hp : p ≠ 2 ∨ ∀ v ∈ D₀,
      Matrix.quditSymplecticTrace p
        ((QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).symm v).1
        ((QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).symm v).2 = 0) :
    ∃ (P : PartialOrder J) (S : Subgroup (Matrix.quditErrorGroup α β J)),
      IsPosetPure hαβ P S ∧
        IsMDSStabilizerPosetCode hαβ P S ∧
        1 < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S) ∧
        Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S) =
          (Fintype.card F) ^ (Fintype.card J - 2 * Module.finrank E D₀) ∧
        quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S) =
          Module.finrank E D₀ + 1 := by
  let σ := (FiniteField.quadraticFrobenius F E).toRingEquiv
  have hσ : Function.Involutive σ := FiniteField.quadraticFrobenius_involutive F E hEF
  let D := σ.galoisDual D₀
  have hD_add : D.toAddSubgroup =
      AddSubgroup.traceAlternatingDual p F E hEF hγ D₀.toAddSubgroup :=
    FiniteField.toAddSubgroup_galoisDual_eq_traceAlternatingDual p F E hEF hγ D₀
  have hD_dual : AddSubgroup.traceAlternatingDual p F E hEF hγ D.toAddSubgroup =
      D₀.toAddSubgroup := by
    rw [← FiniteField.toAddSubgroup_galoisDual_eq_traceAlternatingDual p F E hEF hγ D,
      RingEquiv.galoisDual_galoisDual σ hσ D₀]
  have hdual_lt : AddSubgroup.traceAlternatingDual p F E hEF hγ D.toAddSubgroup <
      D.toAddSubgroup := by
    rw [← SetLike.coe_ssubset_coe]
    change (AddSubgroup.traceAlternatingDual p F E hEF hγ D.toAddSubgroup : Set (J → E)) ⊂
      (D.toAddSubgroup : Set (J → E))
    rw [hD_dual, hD_add]
    exact hiso
  have hp' : p ≠ 2 ∨ ∀ v ∈ AddSubgroup.traceAlternatingDual p F E hEF hγ D.toAddSubgroup,
      Matrix.quditSymplecticTrace p
        ((QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).symm v).1
        ((QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).symm v).2 = 0 := by
    rcases hp with hp2 | htr
    · exact Or.inl hp2
    · right; intro v hv; rw [hD_dual] at hv; exact htr v hv
  obtain ⟨P, S, hpure, hmds, hK_gt, hfin_Q, hdQ⟩ :=
    exists_mdsStabilizerPosetCode_of_traceAlternatingDual_lt hαβ hEF hγ D hdual_lt hp'
  have hfin_add : Module.finrank E D₀ + Module.finrank E D = Fintype.card J :=
    RingEquiv.finrank_add_finrank_galoisDual σ D₀
  have hexp1 : 2 * Module.finrank E D - Fintype.card J =
      Fintype.card J - 2 * Module.finrank E D₀ := by omega
  have hexp2 : Fintype.card J - Module.finrank E D + 1 = Module.finrank E D₀ + 1 := by omega
  rw [hexp1] at hfin_Q
  rw [hexp2] at hdQ
  exact ⟨P, S, hpure, hmds, hK_gt, hfin_Q, hdQ⟩

end ExistenceTheorems


end Papers.arxiv_2410_20993
