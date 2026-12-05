module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine Falvey, Heewon Hah, William
   Sheppard, Brian Sittinger, Rico Vicente, "Enumerating Diagonalizable Matrices over
   $\mathbb{Z}_{p^k}$", arXiv:2412.11358v1, https://arxiv.org/abs/2412.11358. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Papers.arxiv_2412_11358.DiagonalCentralizer

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Totient
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Data.ZMod.LocalRing

/-!
# Asymptotic Proportion of Diagonalizable Matrices and Non-JCF Phenomena

Formalization of Sections 8–9 of Falvey, Hah, Sheppard, Sittinger, and Vicente,
*Enumerating Diagonalizable Matrices over $\mathbb{Z}_{p^k}$* (`arXiv:2412.11358v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Asymptotic proportion of diagonalizable matrices (`Section 8`)**:
  `diagProportion`, `diagProportion_def`, `diagProportion_eq_card_div`,
  `diagProportion_nonneg`, `diagProportion_le_one`,
  `diagProportion_tendsto_inv_factorial`, `diagProportion_tendsto_inv_factorial_eps`.
* **Jordan canonical form phenomena over $\mathbb{Z}_{p^k}$ (`Section 9`)**:
  `zmod_four_nonunique_jcf_example`, `zmod_p_sq_eigenvalue_no_jcf_example`.

## Source correspondence

* Section 8 (`arXiv:2412.11358v1`, lines 959–1001):
  * Proportion $|\mathrm{Diag}_n(\mathbb{Z}_{p^k})| / |M_n(\mathbb{Z}_{p^k})|$:
    `diagProportion`, `diagProportion_def`, `diagProportion_eq_card_div`,
    `diagProportion_nonneg`, `diagProportion_le_one`.
  * Asymptotic limit theorem (Section 8, lines 967–1001):
    `diagProportion_tendsto_inv_factorial`, `diagProportion_tendsto_inv_factorial_eps`.
* Section 9 (`arXiv:2412.11358v1`, lines 1014–1035):
  * Non-unique Jordan canonical form in $M_2(\mathbb{Z}_4)$ (lines 1024–1027):
    `zmod_four_nonunique_jcf_example`.
  * Matrix in $M_2(\mathbb{Z}_{p^2})$ with double eigenvalue $\lambda$ lacking a Jordan
    canonical form over $\mathbb{Z}_{p^2}$ (lines 1033–1034):
    `zmod_p_sq_eigenvalue_no_jcf_example`.
-/

@[expose] public section

namespace Papers.arxiv_2412_11358

/-! ### 1. Asymptotic Proportion of Diagonalizable Matrices (Section 8) -/

section Asymptotics

/-- The proportion `|Diag_n(ZMod (p ^ k))| / |M_n(ZMod (p ^ k))|` of `n × n` matrices over
`ZMod (p ^ k)` that are diagonalizable. -/
noncomputable def diagProportion (n p k : ℕ) : ℝ :=
  ((diagMatSet n (ZMod (p ^ k))).ncard : ℝ) /
    (Nat.card (Matrix (Fin n) (Fin n) (ZMod (p ^ k))) : ℝ)

/-- Definitional unfolding of `diagProportion`. -/
theorem diagProportion_def (n p k : ℕ) :
    diagProportion n p k =
      ((diagMatSet n (ZMod (p ^ k))).ncard : ℝ) /
        (Nat.card (Matrix (Fin n) (Fin n) (ZMod (p ^ k))) : ℝ) := rfl

/-- When `p ^ k ≠ 0`, `diagProportion n p k` equals `(diagMatFinset n (ZMod (p ^ k))).card`
divided by `Nat.card (Matrix (Fin n) (Fin n) (ZMod (p ^ k)))`. -/
theorem diagProportion_eq_card_div (n p k : ℕ) [NeZero (p ^ k)] :
    diagProportion n p k =
      ((diagMatFinset n (ZMod (p ^ k))).card : ℝ) /
        (Nat.card (Matrix (Fin n) (Fin n) (ZMod (p ^ k))) : ℝ) := by
  rw [diagProportion_def, card_diagMatFinset_eq_ncard]

/-- `diagProportion n p k` is always nonnegative. -/
theorem diagProportion_nonneg (n p k : ℕ) : 0 ≤ diagProportion n p k := by
  rw [diagProportion_def]
  positivity

/-- `diagProportion n p k` is at most `1`. -/
theorem diagProportion_le_one (n p k : ℕ) : diagProportion n p k ≤ 1 := by
  rw [diagProportion_def]
  by_cases hfin : Finite (Matrix (Fin n) (Fin n) (ZMod (p ^ k)))
  · have hpos : 0 < Nat.card (Matrix (Fin n) (Fin n) (ZMod (p ^ k))) := Nat.card_pos
    have hle : (diagMatSet n (ZMod (p ^ k))).ncard ≤
        Nat.card (Matrix (Fin n) (Fin n) (ZMod (p ^ k))) := by
      simpa [Set.ncard_univ] using Set.ncard_le_ncard
        (Set.subset_univ (diagMatSet n (ZMod (p ^ k)))) (Set.toFinite Set.univ)
    rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast hle
  · have hinf : Infinite (Matrix (Fin n) (Fin n) (ZMod (p ^ k))) :=
      not_finite_iff_infinite.mp hfin
    have hcard0 : Nat.card (Matrix (Fin n) (Fin n) (ZMod (p ^ k))) = 0 :=
      Nat.card_eq_zero_of_infinite
    rw [hcard0, Nat.cast_zero, div_zero]
    exact zero_le_one

private noncomputable def distinctModPFinset (n p k : ℕ) [NeZero (p ^ k)] (hk : 1 ≤ k) :
    Finset (Sym (ZMod (p ^ k)) n) := by
  classical
  exact Finset.univ.filter fun s : Sym (ZMod (p ^ k)) n ↦
    ((s : Multiset (ZMod (p ^ k))).map
      (ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p))).Nodup

private noncomputable def nonDistinctModPFinset (n p k : ℕ) [NeZero (p ^ k)] (hk : 1 ≤ k) :
    Finset (Sym (ZMod (p ^ k)) n) :=
  Finset.univ \ distinctModPFinset n p k hk

private theorem mem_distinctModPFinset_iff {n p k : ℕ} [NeZero (p ^ k)] (hk : 1 ≤ k)
    {s : Sym (ZMod (p ^ k)) n} :
    s ∈ distinctModPFinset n p k hk ↔
      ((s : Multiset (ZMod (p ^ k))).map
        (ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p))).Nodup := by
  classical
  simp [distinctModPFinset]

private theorem mem_nonDistinctModPFinset_iff {n p k : ℕ} [NeZero (p ^ k)] (hk : 1 ≤ k)
    {s : Sym (ZMod (p ^ k)) n} :
    s ∈ nonDistinctModPFinset n p k hk ↔
      ¬ ((s : Multiset (ZMod (p ^ k))).map
        (ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p))).Nodup := by
  simp [nonDistinctModPFinset, mem_distinctModPFinset_iff hk]

private theorem zmod_castHom_eq_zero_iff_dvd {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (x : ZMod (p ^ k)) :
    ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p) x = 0 ↔ p ∣ x.val := by
  have hcast :
      ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p) x = ((x.val : ℕ) : ZMod p) := by
    nth_rw 1 [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [hcast, ZMod.natCast_eq_zero_iff]

private theorem sigma_subtype_fun_ext {α β : Type*} {P : Finset α → Prop}
    {T₁ T₂ : {T : Finset α // P T}} {f₁ : T₁.1 → β} {f₂ : T₂.1 → β}
    (hT : T₁.1 = T₂.1)
    (hf : ∀ x (hx₁ : x ∈ T₁.1) (hx₂ : x ∈ T₂.1), f₁ ⟨x, hx₁⟩ = f₂ ⟨x, hx₂⟩) :
    (⟨T₁, f₁⟩ : Σ T : {T : Finset α // P T}, T.1 → β) = ⟨T₂, f₂⟩ := by
  rcases T₁ with ⟨T₁, h₁⟩
  rcases T₂ with ⟨T₂, h₂⟩
  dsimp only at hT
  subst hT
  congr 1
  funext ⟨x, hx⟩
  exact hf x hx hx

private theorem card_distinctModPFinset (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    (distinctModPFinset n p k hk).card = Nat.choose p n * (p ^ (k - 1)) ^ n := by
  classical
  have hp : p.Prime := Fact.out
  let φ : ZMod (p ^ k) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p)
  have hpk1_pos : 0 < p ^ (k - 1) := pow_pos hp.pos (k - 1)
  have : NeZero (p ^ (k - 1)) := ⟨hpk1_pos.ne'⟩
  have hsplit : p * p ^ (k - 1) = p ^ k := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk]
  let lift : ZMod p → ZMod (p ^ (k - 1)) → ZMod (p ^ k) :=
    fun x z ↦ ((x.val + p * z.val : ℕ) : ZMod (p ^ k))
  have hlt_lift : ∀ (x : ZMod p) (z : ZMod (p ^ (k - 1))), x.val + p * z.val < p ^ k := by
    intro x z
    have hx_lt : x.val < p := x.val_lt
    have hzx : p * z.val + p ≤ p ^ k := by
      have hz1 : z.val + 1 ≤ p ^ (k - 1) := z.val_lt
      calc p * z.val + p = p * (z.val + 1) := by ring
        _ ≤ p * p ^ (k - 1) := Nat.mul_le_mul_left p hz1
        _ = p ^ k := hsplit
    omega
  have hφ_lift : ∀ x z, φ (lift x z) = x := fun x z ↦ by
    dsimp only [lift]
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_self, zero_mul, add_zero]
  have hdiv_lift : ∀ x z, (((lift x z).val / p : ℕ) : ZMod (p ^ (k - 1))) = z := by
    intro x z
    simp only [lift]
    rw [ZMod.val_natCast_of_lt (hlt_lift x z), Nat.add_mul_div_left _ _ hp.pos,
      Nat.div_eq_of_lt x.val_lt, zero_add, ZMod.natCast_zmod_val]
  have hlift_of_eq : ∀ (x : ZMod p) (y : ZMod (p ^ k)),
      φ y = x → lift x ((y.val / p : ℕ) : ZMod (p ^ (k - 1))) = y := by
    intro x y hy
    have hcast : ((y.val : ℕ) : ZMod p) = x := by
      rw [← map_natCast φ, ZMod.natCast_zmod_val, hy]
    have hmod : y.val % p = x.val := by
      have hv := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast] at hv
    have hdiv_lt : y.val / p < p ^ (k - 1) :=
      Nat.div_lt_of_lt_mul (by rw [hsplit]; exact y.val_lt)
    dsimp only [lift]
    rw [ZMod.val_natCast_of_lt hdiv_lt, ← hmod, Nat.mod_add_div, ZMod.natCast_zmod_val]
  let A := {s : Sym (ZMod (p ^ k)) n // ((s : Multiset (ZMod (p ^ k))).map φ).Nodup}
  let B := Σ T : {T : Finset (ZMod p) // T.card = n}, (T.1 → ZMod (p ^ (k - 1)))
  have hchoose_ex : ∀ (s : A) (x : {x : ZMod p // x ∈ ((s.1 : Multiset _).map φ).toFinset}),
      ∃ y ∈ (s.1 : Multiset (ZMod (p ^ k))), φ y = x.1 := by
    intro s x
    exact Multiset.mem_map.mp (Multiset.mem_toFinset.mp x.2)
  let e : A ≃ B :=
    { toFun := fun s ↦
        let T : {T : Finset (ZMod p) // T.card = n} :=
          ⟨((s.1 : Multiset (ZMod (p ^ k))).map φ).toFinset, by
            rw [Multiset.toFinset_card_of_nodup s.2, Multiset.card_map, Sym.card_coe]⟩
        ⟨T, fun x ↦ (((Classical.choose (hchoose_ex s x)).val / p : ℕ) : ZMod (p ^ (k - 1)))⟩
      invFun := fun ⟨T, f⟩ ↦
        let m : Multiset (ZMod (p ^ k)) := T.1.attach.val.map fun x ↦ lift x.1 (f x)
        have hm_card : m.card = n := by
          rw [Multiset.card_map, Finset.card_val, Finset.card_attach, T.2]
        have hm_map : m.map φ = T.1.val := by
          change (T.1.attach.val.map fun x ↦ lift x.1 (f x)).map φ = T.1.val
          rw [Multiset.map_map]
          have hcon : (T.1.attach.val.map (φ ∘ fun x ↦ lift x.1 (f x))) =
              T.1.attach.val.map Subtype.val :=
            Multiset.map_congr rfl fun x _ ↦ hφ_lift x.1 (f x)
          rw [hcon, Finset.attach_val, Multiset.attach_map_val]
        ⟨⟨m, hm_card⟩, by
          change (m.map φ).Nodup
          rw [hm_map]
          exact T.1.nodup⟩
      left_inv := fun s ↦ by
        apply Subtype.ext
        apply Sym.ext
        let T_s : Finset (ZMod p) := ((s.1 : Multiset (ZMod (p ^ k))).map φ).toFinset
        let m : Multiset (ZMod (p ^ k)) := T_s.attach.val.map fun x ↦
          lift x.1 (((Classical.choose (hchoose_ex s x)).val / p : ℕ) : ZMod (p ^ (k - 1)))
        change m = (s.1 : Multiset (ZMod (p ^ k)))
        have hm_map : m.map φ = T_s.val := by
          change (T_s.attach.val.map _).map φ = T_s.val
          rw [Multiset.map_map]
          have hcon : (T_s.attach.val.map (φ ∘ fun x ↦
              lift x.1 (((Classical.choose (hchoose_ex s x)).val / p : ℕ) :
                ZMod (p ^ (k - 1))))) = T_s.attach.val.map Subtype.val :=
            Multiset.map_congr rfl fun x _ ↦ hφ_lift x.1 _
          rw [hcon, Finset.attach_val, Multiset.attach_map_val]
        have hm_nodup : m.Nodup := Multiset.Nodup.of_map φ (hm_map ▸ T_s.nodup)
        have hs_nodup : (s.1 : Multiset (ZMod (p ^ k))).Nodup := Multiset.Nodup.of_map φ s.2
        rw [hm_nodup.ext hs_nodup]
        intro a
        constructor
        · intro ha
          rw [Multiset.mem_map] at ha
          rcases ha with ⟨x, _, rfl⟩
          have hspec := Classical.choose_spec (hchoose_ex s x)
          rw [hlift_of_eq x.1 _ hspec.2]
          exact hspec.1
        · intro ha
          have ha_map : φ a ∈ (s.1 : Multiset (ZMod (p ^ k))).map φ :=
            Multiset.mem_map_of_mem φ ha
          have ha_T : φ a ∈ T_s := Multiset.mem_toFinset.mpr ha_map
          let x : {x : ZMod p // x ∈ T_s} := ⟨φ a, ha_T⟩
          have hspec := Classical.choose_spec (hchoose_ex s x)
          have heq : Classical.choose (hchoose_ex s x) = a :=
            Multiset.inj_on_of_nodup_map s.2 _ hspec.1 a ha hspec.2
          rw [Multiset.mem_map]
          refine ⟨x, Finset.mem_attach T_s x, ?_⟩
          rw [heq]
          exact hlift_of_eq (φ a) a rfl
      right_inv := fun ⟨T, f⟩ ↦ by
        dsimp only
        let m : Multiset (ZMod (p ^ k)) := T.1.attach.val.map fun x ↦ lift x.1 (f x)
        have hm_map : m.map φ = T.1.val := by
          change (T.1.attach.val.map fun x ↦ lift x.1 (f x)).map φ = T.1.val
          rw [Multiset.map_map]
          have hcon : (T.1.attach.val.map (φ ∘ fun x ↦ lift x.1 (f x))) =
              T.1.attach.val.map Subtype.val :=
            Multiset.map_congr rfl fun x _ ↦ hφ_lift x.1 (f x)
          rw [hcon, Finset.attach_val, Multiset.attach_map_val]
        have hT_eq : (m.map φ).toFinset = T.1 := by
          rw [hm_map, Finset.val_toFinset]
        refine sigma_subtype_fun_ext hT_eq fun x hx₁ hx₂ ↦ ?_
        let s' : A := ⟨⟨m, by rw [Multiset.card_map, Finset.card_val, Finset.card_attach, T.2]⟩,
          by change (m.map φ).Nodup; rw [hm_map]; exact T.1.nodup⟩
        have hspec := Classical.choose_spec (hchoose_ex s' ⟨x, hx₁⟩)
        have hy_mem : Classical.choose (hchoose_ex s' ⟨x, hx₁⟩) ∈ m := hspec.1
        have hφy : φ (Classical.choose (hchoose_ex s' ⟨x, hx₁⟩)) = x := hspec.2
        rw [Multiset.mem_map] at hy_mem
        rcases hy_mem with ⟨u, _, hu_eq⟩
        have hu_x : u.1 = x := by
          rw [← hφy, ← hu_eq, hφ_lift]
        have hu_sub : u = ⟨x, hx₂⟩ := Subtype.ext hu_x
        rw [← hu_eq, hu_sub, hdiv_lift] }
  have hA : (distinctModPFinset n p k hk).card = Fintype.card A := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun s ↦ mem_distinctModPFinset_iff hk)
  have hT_card : Fintype.card {T : Finset (ZMod p) // T.card = n} = Nat.choose p n := by
    have heq : {T : Finset (ZMod p) // T.card = n} ≃
        (Finset.powersetCard n (Finset.univ : Finset (ZMod p))) :=
      Equiv.subtypeEquivRight fun T ↦ by simp
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      ZMod.card]
  rw [hA, Fintype.card_congr e, Fintype.card_sigma]
  have hsum : (∑ T : {T : Finset (ZMod p) // T.card = n},
      Fintype.card (T.1 → ZMod (p ^ (k - 1)))) =
      ∑ _ : {T : Finset (ZMod p) // T.card = n}, (p ^ (k - 1)) ^ n := by
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, T.2]
  rw [hsum, Finset.sum_const, Finset.card_univ, hT_card, smul_eq_mul]

private theorem diagSymCentralizerCard_of_mem_distinctModPFinset {n p k : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) {s : Sym (ZMod (p ^ k)) n} (hs : s ∈ distinctModPFinset n p k hk) :
    diagSymCentralizerCard n p k s = (p ^ (k - 1) * (p - 1)) ^ n := by
  obtain ⟨d, hd⟩ := exists_fun_of_sym s
  rw [diagSymCentralizerCard_eq hd]
  let φ : ZMod (p ^ k) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p)
  have hnodup_map : (Finset.univ.val.map (φ ∘ d)).Nodup := by
    have hnodup := (mem_distinctModPFinset_iff hk).mp hs
    rw [← hd, diagSym_coe, Multiset.map_map] at hnodup
    exact hnodup
  have hinj_φd : Function.Injective (φ ∘ d) := by
    intro i j hij
    exact Multiset.inj_on_of_nodup_map hnodup_map i (Finset.mem_univ i) j (Finset.mem_univ j) hij
  have hinj_d : Function.Injective d := fun i j hij ↦ hinj_φd (congrArg φ hij)
  have hpval0 : ∀ i j : Fin n, i ≠ j → pVal p k (d i - d j) = 0 := by
    intro i j hij
    have hφne : φ (d i - d j) ≠ 0 := by
      rw [map_sub, sub_ne_zero]
      exact fun heq ↦ hij (hinj_φd heq)
    have hndvd : ¬ p ∣ (d i - d j).val := (zmod_castHom_eq_zero_iff_dvd hk (d i - d j)).not.mp hφne
    have hnot_le : ¬ 1 ≤ pVal p k (d i - d j) := by
      rw [pVal_le_iff_pow_dvd_val hk, pow_one]
      exact hndvd
    omega
  rw [card_centralizerGL_diagonal_distinct hk hinj_d, Nat.totient_prime_pow Fact.out hk]
  have hprod : (∏ j : Fin n, ∏ i ∈ Finset.Iio j, p ^ (2 * pVal p k (d i - d j))) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ Finset.prod_eq_one fun i hi ↦ ?_
    rw [hpval0 i j (Finset.mem_Iio.mp hi).ne, mul_zero, pow_zero]
  rw [hprod, mul_one]

private theorem pow_le_two_pow_mul_card_GL (r p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    p ^ (k * r ^ 2) ≤ 2 ^ r * Nat.card (GL (Fin r) (ZMod (p ^ k))) := by
  have hp : p.Prime := Fact.out
  rw [card_GL_fin_zmod_prime_pow r p k hk]
  have hprod_ge : p ^ (r ^ 2) ≤ 2 ^ r * ∏ l ∈ Finset.Icc 1 r, (p ^ r - p ^ (l - 1)) := by
    have hcard : (Finset.Icc 1 r).card = r := by simp
    have h2 : 2 ^ r = ∏ _ ∈ Finset.Icc 1 r, 2 := by rw [Finset.prod_const, hcard]
    have hpr : p ^ (r ^ 2) = ∏ _ ∈ Finset.Icc 1 r, p ^ r := by
      rw [Finset.prod_const, hcard, ← pow_mul, ← pow_two]
    rw [h2, ← Finset.prod_mul_distrib, hpr]
    refine Finset.prod_le_prod fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hr1 : 1 ≤ r := by omega
    have hpr_split : p ^ r = p ^ (r - 1) * p := by
      nth_rw 1 [← Nat.sub_add_cancel hr1]
      rw [pow_succ]
    have hpow_le : p ^ (l - 1) ≤ p ^ (r - 1) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have hsub_ge : p ^ r - p ^ (r - 1) ≤ p ^ r - p ^ (l - 1) :=
      Nat.sub_le_sub_left hpow_le _
    have hfactor : p ^ r - p ^ (r - 1) = p ^ (r - 1) * (p - 1) := by
      rw [hpr_split, Nat.mul_sub_left_distrib, mul_one]
    have h2p : p ≤ 2 * (p - 1) := by have := hp.two_le; omega
    calc p ^ r = p ^ (r - 1) * p := hpr_split
      _ ≤ p ^ (r - 1) * (2 * (p - 1)) := Nat.mul_le_mul_left _ h2p
      _ = 2 * (p ^ r - p ^ (r - 1)) := by rw [hfactor]; ring
      _ ≤ 2 * (p ^ r - p ^ (l - 1)) := Nat.mul_le_mul_left 2 hsub_ge
  have hsplit_exp : k * r ^ 2 = r ^ 2 * (k - 1) + r ^ 2 := by
    calc k * r ^ 2 = r ^ 2 * k := mul_comm _ _
      _ = r ^ 2 * ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk]
      _ = r ^ 2 * (k - 1) + r ^ 2 := by ring
  rw [hsplit_exp, pow_add]
  calc p ^ (r ^ 2 * (k - 1)) * p ^ (r ^ 2)
      ≤ p ^ (r ^ 2 * (k - 1)) * (2 ^ r * ∏ l ∈ Finset.Icc 1 r, (p ^ r - p ^ (l - 1))) :=
        Nat.mul_le_mul_left _ hprod_ge
    _ = 2 ^ r * (p ^ (r ^ 2 * (k - 1)) * ∏ l ∈ Finset.Icc 1 r, (p ^ r - p ^ (l - 1))) := by ring

private theorem pow_le_two_pow_mul_diagSymCentralizerCard {n p k : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) {s : Sym (ZMod (p ^ k)) n} (hs : s ∈ nonDistinctModPFinset n p k hk) :
    p ^ (k * n + 2) ≤ 2 ^ n * diagSymCentralizerCard n p k s := by
  classical
  let φ : ZMod (p ^ k) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p)
  let M : Multiset (ZMod (p ^ k)) := (s : Multiset (ZMod (p ^ k)))
  let S : Finset (ZMod (p ^ k)) := M.toFinset
  let m : ZMod (p ^ k) → ℕ := fun x ↦ M.count x
  have hsum_m : ∑ x ∈ S, m x = n := by
    rw [Multiset.toFinset_sum_count_eq M]
    exact s.2
  have hm_pos : ∀ x ∈ S, 1 ≤ m x := fun x hx ↦
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
  have h2_prod : 2 ^ n = ∏ x ∈ S, 2 ^ (m x) := by
    rw [Finset.prod_pow_eq_pow_sum, hsum_m]
  have hprod_GL : (∏ x ∈ S, p ^ (k * (m x) ^ 2)) ≤
      ∏ x ∈ S, (2 ^ (m x) * Nat.card (GL (Fin (m x)) (ZMod (p ^ k)))) :=
    Finset.prod_le_prod fun x _ ↦ pow_le_two_pow_mul_card_GL (m x) p k hk
  rw [Finset.prod_mul_distrib, ← h2_prod, Finset.prod_pow_eq_pow_sum] at hprod_GL
  rw [card_centralizerGL_diagonal_sym n p k hk s]
  have hcent_eq : 2 ^ n *
      ((∏ x ∈ S, Nat.card (GL (Fin (m x)) (ZMod (p ^ k)))) *
        ∏ xy ∈ S.offDiag, p ^ (m xy.1 * m xy.2 * pVal p k (xy.1 - xy.2))) =
      (2 ^ n * ∏ x ∈ S, Nat.card (GL (Fin (m x)) (ZMod (p ^ k)))) *
        p ^ (∑ xy ∈ S.offDiag, m xy.1 * m xy.2 * pVal p k (xy.1 - xy.2)) := by
    rw [Finset.prod_pow_eq_pow_sum]; ring
  rw [hcent_eq]
  have hexp_ge : k * n + 2 ≤
      (∑ x ∈ S, k * (m x) ^ 2) + ∑ xy ∈ S.offDiag, m xy.1 * m xy.2 * pVal p k (xy.1 - xy.2) := by
    have hm_le_sq : ∀ x ∈ S, m x ≤ (m x) ^ 2 := fun x _ ↦ by nlinarith
    have hsum_le_sq : n ≤ ∑ x ∈ S, (m x) ^ 2 := by
      rw [← hsum_m]
      exact Finset.sum_le_sum hm_le_sq
    by_cases hmult : ∃ x₀ ∈ S, 2 ≤ m x₀
    · rcases hmult with ⟨x₀, hx₀, hm₀⟩
      have hsq₀ : m x₀ + 2 ≤ (m x₀) ^ 2 := by nlinarith
      have hsum_sq : n + 2 ≤ ∑ x ∈ S, (m x) ^ 2 := by
        rw [← hsum_m, ← Finset.add_sum_erase S m hx₀,
          ← Finset.add_sum_erase S (fun x ↦ (m x) ^ 2) hx₀]
        have herase : ∑ x ∈ S.erase x₀, m x ≤ ∑ x ∈ S.erase x₀, (m x) ^ 2 :=
          Finset.sum_le_sum fun x hx ↦ hm_le_sq x (Finset.mem_of_mem_erase hx)
        omega
      have hk_sum : ∑ x ∈ S, k * (m x) ^ 2 = k * ∑ x ∈ S, (m x) ^ 2 := by
        rw [← Finset.mul_sum]
      rw [hk_sum]
      have hkn2 : k * (n + 2) ≤ k * ∑ x ∈ S, (m x) ^ 2 := Nat.mul_le_mul_left k hsum_sq
      have h2k : k * n + 2 ≤ k * (n + 2) := by
        rw [mul_add]
        have : 2 ≤ k * 2 := by nlinarith
        omega
      omega
    · push Not at hmult
      have hnodup_M : M.Nodup := by
        rw [Multiset.nodup_iff_count_le_one]
        intro x
        by_cases hx : x ∈ M
        · have hxS : x ∈ S := Multiset.mem_toFinset.mpr hx
          exact Nat.le_of_lt_succ (hmult x hxS)
        · rw [Multiset.count_eq_zero.mpr hx]
          exact Nat.zero_le 1
      have hnot_nodup : ¬ (M.map φ).Nodup := (mem_nonDistinctModPFinset_iff hk).mp hs
      have hnot_inj : ¬ (∀ x ∈ M, ∀ y ∈ M, φ x = φ y → x = y) := fun hinj ↦
        hnot_nodup (hnodup_M.map_on hinj)
      push Not at hnot_inj
      rcases hnot_inj with ⟨x₀, hx₀, y₀, hy₀, hφeq, hne⟩
      have hx₀S : x₀ ∈ S := Multiset.mem_toFinset.mpr hx₀
      have hy₀S : y₀ ∈ S := Multiset.mem_toFinset.mpr hy₀
      have hdvd : p ∣ (x₀ - y₀).val := by
        rw [← zmod_castHom_eq_zero_iff_dvd hk, map_sub, hφeq, sub_self]
      have hpval₁ : 1 ≤ pVal p k (x₀ - y₀) := by
        rw [pVal_le_iff_pow_dvd_val hk, pow_one]
        exact hdvd
      have hpval₂ : 1 ≤ pVal p k (y₀ - x₀) := by
        rw [show y₀ - x₀ = -(x₀ - y₀) by ring, pVal_neg]
        exact hpval₁
      have hpair_sub : ({(x₀, y₀), (y₀, x₀)} : Finset (ZMod (p ^ k) × ZMod (p ^ k))) ⊆
          S.offDiag := by
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_offDiag,
          Finset.mem_offDiag]
        exact ⟨⟨hx₀S, hy₀S, hne⟩, ⟨hy₀S, hx₀S, hne.symm⟩⟩
      have hpair_ne : (x₀, y₀) ≠ (y₀, x₀) := fun h ↦ hne (congrArg Prod.fst h)
      have hsum_off : 2 ≤ ∑ xy ∈ S.offDiag, m xy.1 * m xy.2 * pVal p k (xy.1 - xy.2) := by
        have hx1 : 1 ≤ m x₀ := hm_pos x₀ hx₀S
        have hy1 : 1 ≤ m y₀ := hm_pos y₀ hy₀S
        have h1 : 1 ≤ m x₀ * m y₀ * pVal p k (x₀ - y₀) :=
          Nat.mul_pos (Nat.mul_pos hx1 hy1) hpval₁
        have h2 : 1 ≤ m y₀ * m x₀ * pVal p k (y₀ - x₀) :=
          Nat.mul_pos (Nat.mul_pos hy1 hx1) hpval₂
        calc 2 = 1 + 1 := rfl
          _ ≤ m x₀ * m y₀ * pVal p k (x₀ - y₀) + m y₀ * m x₀ * pVal p k (y₀ - x₀) :=
            Nat.add_le_add h1 h2
          _ = ∑ xy ∈ ({(x₀, y₀), (y₀, x₀)} : Finset (ZMod (p ^ k) × ZMod (p ^ k))),
                m xy.1 * m xy.2 * pVal p k (xy.1 - xy.2) := by
            rw [Finset.sum_pair hpair_ne]
          _ ≤ ∑ xy ∈ S.offDiag, m xy.1 * m xy.2 * pVal p k (xy.1 - xy.2) :=
            Finset.sum_le_sum_of_subset hpair_sub
      have hk_sum : k * n ≤ ∑ x ∈ S, k * (m x) ^ 2 := by
        rw [← Finset.mul_sum]
        exact Nat.mul_le_mul_left k hsum_le_sq
      omega
  have hp_pow : p ^ (k * n + 2) ≤
      p ^ ((∑ x ∈ S, k * (m x) ^ 2) + ∑ xy ∈ S.offDiag, m xy.1 * m xy.2 * pVal p k (xy.1 - xy.2)) :=
    Nat.pow_le_pow_right (Fact.out : p.Prime).pos hexp_ge
  rw [pow_add p (∑ x ∈ S, k * (m x) ^ 2)] at hp_pow
  exact hp_pow.trans (Nat.mul_le_mul_right _ hprod_GL)

private theorem card_GL_le_pow (n p k : ℕ) [Fact p.Prime] :
    Nat.card (GL (Fin n) (ZMod (p ^ k))) ≤ p ^ (k * n ^ 2) := by
  rw [← card_matrix_fin_zmod_prime_pow n p k, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective Units.val Units.val_injective

private theorem card_nonDistinctModPFinset_le (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    (nonDistinctModPFinset n p k hk).card ≤ p ^ (k * n) := by
  have hle1 : (nonDistinctModPFinset n p k hk).card ≤ Fintype.card (Sym (ZMod (p ^ k)) n) := by
    simpa only [Fintype.card_coe] using Finset.card_le_univ (nonDistinctModPFinset n p k hk)
  have hle2 : Fintype.card (Sym (ZMod (p ^ k)) n) ≤
      Fintype.card (Fin n → ZMod (p ^ k)) :=
    Fintype.card_le_of_surjective diagSym exists_fun_of_sym
  have hcard_fun : Fintype.card (Fin n → ZMod (p ^ k)) = p ^ (k * n) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
  exact hle1.trans (hle2.trans_eq hcard_fun)

private noncomputable def mainTermExpr (n p : ℕ) : ℝ :=
  ((Nat.choose p n : ℝ) / ((p : ℝ) - 1) ^ n) *
    ∏ l ∈ Finset.Icc 1 n, (1 - 1 / (p : ℝ) ^ (n + 1 - l))

private theorem mainTerm_eq_expr (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    ((distinctModPFinset n p k hk).card : ℝ) *
        (Nat.card (GL (Fin n) (ZMod (p ^ k))) : ℝ) /
        ((p ^ (k - 1) * (p - 1)) ^ n : ℕ) / (p : ℝ) ^ (k * n ^ 2) =
      mainTermExpr n p := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hcast_sub1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [card_distinctModPFinset n p k hk, card_GL_fin_zmod_prime_pow n p k hk]
  push_cast
  rw [hcast_sub1]
  have hpow_kn2 : (p : ℝ) ^ (k * n ^ 2) = (p : ℝ) ^ (n ^ 2 * (k - 1)) * (p : ℝ) ^ (n ^ 2) := by
    rw [← pow_add]
    congr 1
    calc k * n ^ 2 = n ^ 2 * k := mul_comm _ _
      _ = n ^ 2 * ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk]
      _ = n ^ 2 * (k - 1) + n ^ 2 := by ring
  have hprod_cast : (∏ l ∈ Finset.Icc 1 n, ((p ^ n - p ^ (l - 1) : ℕ) : ℝ)) =
      ∏ l ∈ Finset.Icc 1 n, ((p : ℝ) ^ n - (p : ℝ) ^ (l - 1)) := by
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    rw [Nat.cast_sub (Nat.pow_le_pow_right hp.pos (by omega))]
    push_cast
    rfl
  have hprod_pn : (p : ℝ) ^ (n ^ 2) = ∏ _ ∈ Finset.Icc 1 n, (p : ℝ) ^ n := by
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul, ← pow_two]
  have hprod_div : (∏ l ∈ Finset.Icc 1 n, ((p : ℝ) ^ n - (p : ℝ) ^ (l - 1))) /
      (p : ℝ) ^ (n ^ 2) = ∏ l ∈ Finset.Icc 1 n, (1 - 1 / (p : ℝ) ^ (n + 1 - l)) := by
    rw [hprod_pn, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hsplit_l : (p : ℝ) ^ n = (p : ℝ) ^ (l - 1) * (p : ℝ) ^ (n + 1 - l) := by
      rw [← pow_add]
      congr 1
      omega
    have hpn_ne : (p : ℝ) ^ n ≠ 0 := pow_ne_zero n hp_ne
    rw [sub_div, div_self hpn_ne]
    congr 1
    rw [hsplit_l, div_mul_eq_div_div, div_self (pow_ne_zero _ hp_ne)]
  rw [hprod_cast, hpow_kn2, mainTermExpr, ← hprod_div, mul_pow]
  have hpk1_ne : ((p : ℝ) ^ (k - 1)) ^ n ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp_ne)
  have hpk_n2_ne : (p : ℝ) ^ (n ^ 2 * (k - 1)) ≠ 0 := pow_ne_zero _ hp_ne
  have hpn2_ne : (p : ℝ) ^ (n ^ 2) ≠ 0 := pow_ne_zero _ hp_ne
  have hp1n_ne : ((p : ℝ) - 1) ^ n ≠ 0 := pow_ne_zero _ hp1_ne
  field_simp

private theorem abs_diagProportion_sub_mainTermExpr_le (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    |diagProportion n p k - mainTermExpr n p| ≤ (2 : ℝ) ^ n / (p : ℝ) ^ 2 := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  rw [diagProportion_eq_card_div, card_matrix_fin_zmod_prime_pow n p k,
    card_diagMatFinset_eq_sum_sym_div n p k hk]
  have hsplit_sum :
      (∑ s : Sym (ZMod (p ^ k)) n,
        Nat.card (GL (Fin n) (ZMod (p ^ k))) / diagSymCentralizerCard n p k s) =
      (∑ s ∈ distinctModPFinset n p k hk,
        Nat.card (GL (Fin n) (ZMod (p ^ k))) / diagSymCentralizerCard n p k s) +
      (∑ s ∈ nonDistinctModPFinset n p k hk,
        Nat.card (GL (Fin n) (ZMod (p ^ k))) / diagSymCentralizerCard n p k s) := by
    rw [nonDistinctModPFinset, add_comm]
    exact (Finset.sum_sdiff (Finset.subset_univ (distinctModPFinset n p k hk))).symm
  rw [hsplit_sum, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, Nat.cast_pow, add_div]
  have hmain_sum :
      (∑ s ∈ distinctModPFinset n p k hk,
        ((Nat.card (GL (Fin n) (ZMod (p ^ k))) / diagSymCentralizerCard n p k s : ℕ) : ℝ)) /
        (p : ℝ) ^ (k * n ^ 2) = mainTermExpr n p := by
    have hterm : ∀ s ∈ distinctModPFinset n p k hk,
        ((Nat.card (GL (Fin n) (ZMod (p ^ k))) / diagSymCentralizerCard n p k s : ℕ) : ℝ) =
        (Nat.card (GL (Fin n) (ZMod (p ^ k))) : ℝ) / ((p ^ (k - 1) * (p - 1)) ^ n : ℕ) := by
      intro s hs
      have hdvd := diagSymCentralizerCard_dvd_GL n p k s
      have hpos := diagSymCentralizerCard_pos n p k s
      rw [Nat.cast_div hdvd (by exact_mod_cast hpos.ne'),
        diagSymCentralizerCard_of_mem_distinctModPFinset hk hs]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ← mul_div_assoc, mainTerm_eq_expr n p k hk]
  rw [hmain_sum, add_sub_cancel_left]
  set errSum : ℝ :=
    (∑ s ∈ nonDistinctModPFinset n p k hk,
      ((Nat.card (GL (Fin n) (ZMod (p ^ k))) / diagSymCentralizerCard n p k s : ℕ) : ℝ)) /
      (p : ℝ) ^ (k * n ^ 2)
  have herr_nonneg : 0 ≤ errSum := by positivity
  rw [abs_of_nonneg herr_nonneg]
  have hterm_le : ∀ s ∈ nonDistinctModPFinset n p k hk,
      ((Nat.card (GL (Fin n) (ZMod (p ^ k))) / diagSymCentralizerCard n p k s : ℕ) : ℝ) ≤
      (2 : ℝ) ^ n * (p : ℝ) ^ (k * n ^ 2) / (p : ℝ) ^ (k * n + 2) := by
    intro s hs
    have hdvd := diagSymCentralizerCard_dvd_GL n p k s
    have hpos := diagSymCentralizerCard_pos n p k s
    rw [Nat.cast_div hdvd (by exact_mod_cast hpos.ne')]
    have hGL_le : (Nat.card (GL (Fin n) (ZMod (p ^ k))) : ℝ) ≤ (p : ℝ) ^ (k * n ^ 2) := by
      exact_mod_cast card_GL_le_pow n p k
    have hcent_ge : (p : ℝ) ^ (k * n + 2) ≤ (2 : ℝ) ^ n * (diagSymCentralizerCard n p k s : ℝ) := by
      exact_mod_cast pow_le_two_pow_mul_diagSymCentralizerCard hk hs
    have hcent_pos : (0 : ℝ) < diagSymCentralizerCard n p k s := by exact_mod_cast hpos
    rw [div_le_div_iff₀ hcent_pos (pow_pos hp_pos _)]
    calc (Nat.card (GL (Fin n) (ZMod (p ^ k))) : ℝ) * (p : ℝ) ^ (k * n + 2)
        ≤ (p : ℝ) ^ (k * n ^ 2) * (p : ℝ) ^ (k * n + 2) :=
          mul_le_mul_of_nonneg_right hGL_le (by positivity)
      _ ≤ (p : ℝ) ^ (k * n ^ 2) * ((2 : ℝ) ^ n * (diagSymCentralizerCard n p k s : ℝ)) :=
          mul_le_mul_of_nonneg_left hcent_ge (by positivity)
      _ = (2 : ℝ) ^ n * (p : ℝ) ^ (k * n ^ 2) * (diagSymCentralizerCard n p k s : ℝ) := by ring
  have hsum_le :
      (∑ s ∈ nonDistinctModPFinset n p k hk,
        ((Nat.card (GL (Fin n) (ZMod (p ^ k))) / diagSymCentralizerCard n p k s : ℕ) : ℝ)) ≤
      (p : ℝ) ^ (k * n) * ((2 : ℝ) ^ n * (p : ℝ) ^ (k * n ^ 2) / (p : ℝ) ^ (k * n + 2)) := by
    have h1 := Finset.sum_le_sum hterm_le
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard : ((nonDistinctModPFinset n p k hk).card : ℝ) ≤ (p : ℝ) ^ (k * n) := by
      exact_mod_cast card_nonDistinctModPFinset_le n p k hk
    exact h1.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hdiv_le : errSum ≤
      ((p : ℝ) ^ (k * n) * ((2 : ℝ) ^ n * (p : ℝ) ^ (k * n ^ 2) / (p : ℝ) ^ (k * n + 2))) /
        (p : ℝ) ^ (k * n ^ 2) :=
    div_le_div_of_nonneg_right hsum_le (by positivity)
  refine hdiv_le.trans_eq ?_
  have hpk_n2_ne : (p : ℝ) ^ (k * n ^ 2) ≠ 0 := pow_ne_zero _ hp_ne
  have hpk_n_ne : (p : ℝ) ^ (k * n + 2) ≠ 0 := pow_ne_zero _ hp_ne
  rw [pow_add] at hpk_n_ne ⊢
  field_simp

private theorem mainTermExpr_tendsto (n : ℕ) (hn : 1 ≤ n) :
    Filter.Tendsto (fun p : ℕ ↦ mainTermExpr n p)
      Filter.atTop (nhds (1 / (Nat.factorial n : ℝ))) := by
  let g : ℕ → ℝ := fun p ↦
    (1 / (Nat.factorial n : ℝ)) * ((p : ℝ) / ((p : ℝ) - 1)) *
      (∏ i ∈ Finset.range (n - 1), (1 - (i : ℝ) / ((p : ℝ) - 1))) *
      (∏ l ∈ Finset.Icc 1 n, (1 - 1 / (p : ℝ) ^ (n + 1 - l)))
  have hcongr : ∀ᶠ p : ℕ in Filter.atTop, mainTermExpr n p = g p := by
    rw [Filter.eventually_atTop]
    refine ⟨max n 2, fun p hp ↦ ?_⟩
    have hnp : n ≤ p := le_trans (le_max_left n 2) hp
    have h2p : 2 ≤ p := le_trans (le_max_right n 2) hp
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast h2p
      linarith
    have hchoose : (Nat.choose p n : ℝ) / ((p : ℝ) - 1) ^ n =
        (1 / (Nat.factorial n : ℝ)) * ((p : ℝ) / ((p : ℝ) - 1)) *
          ∏ i ∈ Finset.range (n - 1), (1 - (i : ℝ) / ((p : ℝ) - 1)) := by
      have hdesc : (Nat.descFactorial p n : ℝ) =
          (Nat.factorial n : ℝ) * (Nat.choose p n : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose p n
      have hprod_desc : (Nat.descFactorial p n : ℝ) =
          (p : ℝ) * ∏ i ∈ Finset.range (n - 1), ((p : ℝ) - 1 - (i : ℝ)) := by
        rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
        have hcast_prod : (∏ i ∈ Finset.range n, ((p - i : ℕ) : ℝ)) =
            ∏ i ∈ Finset.range n, ((p : ℝ) - (i : ℝ)) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hip : i ≤ p := (Finset.mem_range.mp hi).le.trans hnp
          rw [Nat.cast_sub hip]
        rw [hcast_prod, ← Nat.sub_add_cancel hn, Finset.prod_range_succ']
        simp only [Nat.cast_zero, sub_zero, mul_comm _ (p : ℝ), Nat.cast_add, Nat.cast_one]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        ring
      have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero n
      have hchoose_eq : (Nat.choose p n : ℝ) =
          (1 / (Nat.factorial n : ℝ)) *
            ((p : ℝ) * ∏ i ∈ Finset.range (n - 1), ((p : ℝ) - 1 - (i : ℝ))) := by
        rw [← hprod_desc, hdesc, one_div, inv_mul_cancel_left₀ hfac_ne]
      have hp1_pow : ((p : ℝ) - 1) ^ n =
          ((p : ℝ) - 1) * ((p : ℝ) - 1) ^ (n - 1) := by
        nth_rw 1 [← Nat.sub_add_cancel hn]
        rw [pow_succ']
      have hp1_prod : ((p : ℝ) - 1) ^ (n - 1) =
          ∏ _ ∈ Finset.range (n - 1), ((p : ℝ) - 1) := by
        rw [Finset.prod_const, Finset.card_range]
      have hprod_div : (∏ i ∈ Finset.range (n - 1), ((p : ℝ) - 1 - (i : ℝ))) /
          ∏ _ ∈ Finset.range (n - 1), ((p : ℝ) - 1) =
          ∏ i ∈ Finset.range (n - 1), (1 - (i : ℝ) / ((p : ℝ) - 1)) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [sub_div, div_self hp1_ne]
      rw [hchoose_eq, hp1_pow, hp1_prod, mul_div_assoc, mul_div_mul_comm, hprod_div,
        ← mul_assoc]
    simp only [mainTermExpr, g, hchoose]
  have h0 : Filter.Tendsto (fun p : ℕ ↦ (p : ℝ) / ((p : ℝ) - 1)) Filter.atTop (nhds 1) := by
    have hsub : Filter.Tendsto (fun p : ℕ ↦ (p : ℝ) - 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
    have hdiv : Filter.Tendsto (fun p : ℕ ↦ (1 : ℝ) / ((p : ℝ) - 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsub
    have hcon : ∀ᶠ p : ℕ in Filter.atTop,
        (p : ℝ) / ((p : ℝ) - 1) = 1 + (1 : ℝ) / ((p : ℝ) - 1) := by
      rw [Filter.eventually_atTop]
      refine ⟨2, fun p hp ↦ ?_⟩
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp
        linarith
      field_simp
      ring
    have hadd : Filter.Tendsto (fun p : ℕ ↦ 1 + (1 : ℝ) / ((p : ℝ) - 1)) Filter.atTop (nhds 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hdiv
    exact hadd.congr' (hcon.mono fun _ h ↦ h.symm)
  have h1 : ∀ i ∈ Finset.range (n - 1),
      Filter.Tendsto (fun p : ℕ ↦ 1 - (i : ℝ) / ((p : ℝ) - 1)) Filter.atTop (nhds 1) := by
    intro i _
    have hsub : Filter.Tendsto (fun p : ℕ ↦ (p : ℝ) - 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
    have hdiv : Filter.Tendsto (fun p : ℕ ↦ (i : ℝ) / ((p : ℝ) - 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsub
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
  have h2 : ∀ l ∈ Finset.Icc 1 n,
      Filter.Tendsto (fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ (n + 1 - l)) Filter.atTop (nhds 1) := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    have hpos : 0 < n + 1 - l := by omega
    have hpow : Filter.Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (n + 1 - l)) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop hpos.ne').comp tendsto_natCast_atTop_atTop
    have hdiv : Filter.Tendsto (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ) ^ (n + 1 - l))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hpow
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
  have hg : Filter.Tendsto g Filter.atTop (nhds (1 / (Nat.factorial n : ℝ))) := by
    have hp1 : Filter.Tendsto (fun p : ℕ ↦ ∏ i ∈ Finset.range (n - 1),
        (1 - (i : ℝ) / ((p : ℝ) - 1))) Filter.atTop (nhds 1) := by
      simpa only [Finset.prod_const_one] using tendsto_finsetProd (Finset.range (n - 1)) h1
    have hp2 : Filter.Tendsto (fun p : ℕ ↦ ∏ l ∈ Finset.Icc 1 n,
        (1 - 1 / (p : ℝ) ^ (n + 1 - l))) Filter.atTop (nhds 1) := by
      simpa only [Finset.prod_const_one] using tendsto_finsetProd (Finset.Icc 1 n) h2
    have hmul :=
      ((tendsto_const_nhds (x := (1 / (Nat.factorial n : ℝ)))).mul h0).mul (hp1.mul hp2)
    simpa only [g, mul_one, mul_assoc] using hmul
  exact hg.congr' (hcongr.mono fun _ h ↦ h.symm)

/-- For fixed positive integers `n` (`1 ≤ n`) and `k` (`1 ≤ k`), the proportion of diagonalizable
`n × n` matrices over `ZMod (p ^ k)` tends to `1 / n!` as `p → ∞` through primes. -/
theorem diagProportion_tendsto_inv_factorial (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Filter.Tendsto (fun p : ℕ ↦ diagProportion n p k)
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime})
      (nhds (1 / (Nat.factorial n : ℝ))) := by
  let f := Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}
  have hmain : Filter.Tendsto (fun p : ℕ ↦ mainTermExpr n p)
      f (nhds (1 / (Nat.factorial n : ℝ))) :=
    (mainTermExpr_tendsto n hn).mono_left inf_le_left
  have herr_bound : Filter.Tendsto (fun p : ℕ ↦ (2 : ℝ) ^ n / (p : ℝ) ^ 2) f (nhds 0) := by
    have hpow : Filter.Tendsto (fun p : ℕ ↦ (p : ℝ) ^ 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact (tendsto_const_nhds.div_atTop hpow).mono_left inf_le_left
  have hdiff : Filter.Tendsto (fun p : ℕ ↦ diagProportion n p k - mainTermExpr n p) f (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_bound ?_ ?_
    · exact Filter.Eventually.of_forall fun _ ↦ abs_nonneg _
    · rw [Filter.eventually_inf_principal]
      refine Filter.Eventually.of_forall fun p hp ↦ ?_
      have : Fact p.Prime := ⟨hp⟩
      exact abs_diagProportion_sub_mainTermExpr_le n p k hk
  simpa only [add_sub_cancel, add_zero] using hmain.add hdiff

/-- Explicit `ε`-`N` formulation of `diagProportion_tendsto_inv_factorial`. -/
theorem diagProportion_tendsto_inv_factorial_eps (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∀ ε > 0, ∃ N : ℕ, ∀ p ≥ N, p.Prime →
      |diagProportion n p k - 1 / (Nat.factorial n : ℝ)| < ε := by
  intro ε hε
  have hlim := (Metric.tendsto_nhds.mp (diagProportion_tendsto_inv_factorial n k hn hk)) ε hε
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop] at hlim
  rcases hlim with ⟨N, hN⟩
  refine ⟨N, fun p hpN hp ↦ ?_⟩
  simpa [Real.dist_eq] using hN p hpN hp

end Asymptotics

/-! ### 2. Non-Unique and Non-Existent Jordan Canonical Forms (Section 9) -/

section FutureRemarks

/-- Over `ZMod 4`, the two distinct Jordan blocks `J₀ = Matrix.of ![![0, 1], ![0, 0]]` and
`J₂ = Matrix.of ![![2, 1], ![0, 2]]` are conjugate via `P = Matrix.of ![![1, 0], ![2, 1]]`. -/
theorem zmod_four_nonunique_jcf_example :
    let J₀ : Matrix (Fin 2) (Fin 2) (ZMod 4) := Matrix.of ![![0, 1], ![0, 0]]
    let J₂ : Matrix (Fin 2) (Fin 2) (ZMod 4) := Matrix.of ![![2, 1], ![0, 2]]
    ∃ P : GL (Fin 2) (ZMod 4),
      (P : Matrix (Fin 2) (Fin 2) (ZMod 4)) = Matrix.of ![![1, 0], ![2, 1]] ∧
      (P : Matrix (Fin 2) (Fin 2) (ZMod 4)) * J₂ * (↑P⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod 4)) =
        J₀ ∧
      IsConj J₀ J₂ ∧ J₀ ≠ J₂ := by
  intro J₀ J₂
  let P : GL (Fin 2) (ZMod 4) :=
    ⟨Matrix.of ![![1, 0], ![2, 1]], Matrix.of ![![1, 0], ![2, 1]], by decide, by decide⟩
  refine ⟨P, rfl, by decide, ⟨P⁻¹, by rw [SemiconjBy]; decide⟩, by decide⟩

/-- For any prime `p` and `lam : ZMod (p ^ 2)`, the matrix
`A = Matrix.of ![![lam, (p : ZMod (p ^ 2))], ![0, lam]]` has characteristic polynomial
`(X - C lam) ^ 2`, yet is not conjugate over `ZMod (p ^ 2)` to any `2 × 2` Jordan canonical form
(either diagonal `Matrix.diagonal ![μ, μ']` or Jordan block `Matrix.of ![![μ, 1], ![0, μ]]`). -/
theorem zmod_p_sq_eigenvalue_no_jcf_example (p : ℕ) [Fact p.Prime] (lam : ZMod (p ^ 2)) :
    let A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) :=
      Matrix.of ![![lam, (p : ZMod (p ^ 2))], ![0, lam]]
    A.charpoly = (Polynomial.X - Polynomial.C lam) ^ 2 ∧
      ¬ A.IsDiagonalizable ∧
      (∀ μ μ' : ZMod (p ^ 2), ¬ IsConj A (Matrix.diagonal ![μ, μ'])) ∧
      (∀ μ : ZMod (p ^ 2), ¬ IsConj A (Matrix.of ![![μ, 1], ![0, μ]])) := by
  intro A
  have hp : p.Prime := Fact.out
  have hp_ne0 : (p : ZMod (p ^ 2)) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos h0
    nlinarith [hp.two_le]
  have hchar : A.charpoly = (Polynomial.X - Polynomial.C lam) ^ 2 := by
    have hUT : A.IsUpperTriangular := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [A]
    rw [Matrix.charpoly_of_isUpperTriangular A hUT, Fin.prod_univ_two]
    simp [A, sq]
  let φ : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p)
  have hnot_diag_pair : ∀ μ μ' : ZMod (p ^ 2), ¬ IsConj A (Matrix.diagonal ![μ, μ']) := by
    intro μ μ' hconj
    obtain ⟨P, hP⟩ := hconj.symm
    let PM : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) := P
    have hcomm : PM * Matrix.diagonal ![μ, μ'] = A * PM := hP.eq
    have hdet : IsUnit PM.det := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
    have hdet_φ : φ PM.det ≠ 0 :=
      (isUnit_det_iff_zmodCast_ne_zero (n := 2) (p := p) (k := 2) (by decide) PM).mp hdet
    have hdet_eq : φ PM.det = φ (PM 0 0) * φ (PM 1 1) - φ (PM 0 1) * φ (PM 1 0) := by
      rw [Matrix.det_fin_two, map_sub, map_mul, map_mul]
    have h10_or_11 : φ (PM 1 0) ≠ 0 ∨ φ (PM 1 1) ≠ 0 := by
      by_contra! hzero
      rw [hzero.1, hzero.2, mul_zero, mul_zero, sub_zero] at hdet_eq
      exact hdet_φ hdet_eq
    have hr10 : PM 1 0 * μ = lam * PM 1 0 := by
      have h := congr_fun₂ hcomm 1 0
      simpa [PM, A, Matrix.mul_apply, Fin.sum_univ_two] using h
    have hr11 : PM 1 1 * μ' = lam * PM 1 1 := by
      have h := congr_fun₂ hcomm 1 1
      simpa [PM, A, Matrix.mul_apply, Fin.sum_univ_two] using h
    have hr00 : PM 0 0 * μ = lam * PM 0 0 + (p : ZMod (p ^ 2)) * PM 1 0 := by
      have h := congr_fun₂ hcomm 0 0
      simpa [PM, A, Matrix.mul_apply, Fin.sum_univ_two] using h
    have hr01 : PM 0 1 * μ' = lam * PM 0 1 + (p : ZMod (p ^ 2)) * PM 1 1 := by
      have h := congr_fun₂ hcomm 0 1
      simpa [PM, A, Matrix.mul_apply, Fin.sum_univ_two] using h
    rcases h10_or_11 with h10 | h11
    · have hu : IsUnit (PM 1 0) :=
        (ZMod.isUnit_prime_pow_iff_castHom_ne_zero p 2 (by decide) (PM 1 0)).mpr h10
      have hμ : μ = lam := hu.mul_left_inj.mp (by rw [mul_comm, hr10])
      rw [hμ] at hr00
      have hp0 : (p : ZMod (p ^ 2)) * PM 1 0 = 0 := by
        linear_combination -hr00
      exact hp_ne0 (hu.mul_left_eq_zero.mp hp0)
    · have hu : IsUnit (PM 1 1) :=
        (ZMod.isUnit_prime_pow_iff_castHom_ne_zero p 2 (by decide) (PM 1 1)).mpr h11
      have hμ' : μ' = lam := hu.mul_left_inj.mp (by rw [mul_comm, hr11])
      rw [hμ'] at hr01
      have hp0 : (p : ZMod (p ^ 2)) * PM 1 1 = 0 := by
        linear_combination -hr01
      exact hp_ne0 (hu.mul_left_eq_zero.mp hp0)
  have hnot_diag : ¬ A.IsDiagonalizable := by
    rw [Matrix.isDiagonalizable_iff_exists_isConj]
    rintro ⟨d, hd⟩
    have hd_eq : d = ![d 0, d 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hd_eq] at hd
    exact hnot_diag_pair (d 0) (d 1) hd
  have hnot_jcf : ∀ μ : ZMod (p ^ 2), ¬ IsConj A (Matrix.of ![![μ, 1], ![0, μ]]) := by
    intro μ hconj
    let J : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) := Matrix.of ![![μ, 1], ![0, μ]]
    obtain ⟨P, hP⟩ := hconj
    have hmul : (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) * A =
        J * (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) := hP.eq
    have hmap : ((P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))).map φ) * (A.map φ) =
        (J.map φ) * ((P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))).map φ) := by
      have h := congrArg (Matrix.map · φ) hmul
      simpa only [← RingHom.mapMatrix_apply, map_mul] using h
    have hA_map : A.map φ = φ lam • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, φ, map_natCast]
    rw [hA_map, Matrix.mul_smul, Matrix.mul_one] at hmap
    have hinv : ((P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))).map φ) *
        ((↑P⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))).map φ) = 1 := by
      have h1 : (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) *
          (↑P⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) = 1 := by simp
      have h2 := congrArg (Matrix.map · φ) h1
      simpa only [← RingHom.mapMatrix_apply, map_mul, map_one] using h2
    have hJ_eq : φ lam • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) = J.map φ := by
      calc φ lam • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))
          = (φ lam • ((P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))).map φ)) *
              ((↑P⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))).map φ) := by
            rw [Matrix.smul_mul, hinv]
        _ = (J.map φ * ((P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))).map φ)) *
              ((↑P⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))).map φ) := by rw [hmap]
        _ = J.map φ := by rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
    have h01 := congr_fun₂ hJ_eq 0 1
    simp [J] at h01
  exact ⟨hchar, hnot_diag, hnot_diag_pair, hnot_jcf⟩

end FutureRemarks

end Papers.arxiv_2412_11358
