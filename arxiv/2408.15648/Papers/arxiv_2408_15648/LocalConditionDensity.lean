module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v3), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2408_15648.ProjectiveBoxDensity
import Mathlib.Data.Nat.Totient

/-!
# Local Conditions modulo Prime Powers, Affine Liftings, and Local Densities

Formalizes cardinalities of projective spaces `ℙ^m(ℤ / p^n ℤ)` over prime-power residue rings,
surjectivity of the prime-power reduction map `projRedPrimePow : ℙ^m(ℚ) → ℙ^m(ℤ / p^n ℤ)`, subsets
of `ℙ^{2d+1}(ℚ)` defined by local conditions modulo `p^{n_p}`, their mod-`p^{n_p}` and integral
affine liftings, periodic integer-box counting and Chinese Remainder Theorem multiplicativity, and
the local projective and affine densities `π(𝒮_p)` and `π(S_p)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15648.barAffineLifting`,
  `Papers.arxiv_2408_15648.natCard_barAffineLifting`,
  `Papers.arxiv_2408_15648.natCard_hasUnitCoord_zmod_prime_pow`,
  `Papers.arxiv_2408_15648.natCard_ringProj_zmod_prime_pow_mul`: mod-`p^n` affine liftings and
  cardinalities of unit-entry tuples and `ℙ^m(ℤ / p^n ℤ)`.
* `Papers.arxiv_2408_15648.projRedPrimePow_surjective`: surjectivity of mod-`p^n` reduction on
  `ℙ^m(ℚ)` for `m ≥ 1`.
* `Papers.arxiv_2408_15648.localConditionSet`,
  `Papers.arxiv_2408_15648.IsDefinedByLocalConditionAt`,
  `Papers.arxiv_2408_15648.affineLiftingAt`,
  `Papers.arxiv_2408_15648.affineLiftingAt_localConditionSet`: local condition sets and canonical
  integral affine liftings `S_p ⊆ ℤ^{2d+2}`.
* `Papers.arxiv_2408_15648.localProjDensity`, `Papers.arxiv_2408_15648.localAffineDensity`,
  `Papers.arxiv_2408_15648.hasAffineBoxDensity_affineLiftingAt`,
  `Papers.arxiv_2408_15648.localProjDensity_eq_div`,
  `Papers.arxiv_2408_15648.intBoxCount_biInter_affineLiftingAt`: local densities `π(𝒮_p)` and
  `π(S_p)`, affine box density convergence, comparison factor `1 - p^{-(2d+2)}`, and the 2-to-1
  relation `# S(r⃗) = 2 # 𝒮(r⃗)` for global intersections.

## Source correspondence

* `arXiv:2408.15648v3`, Section 3.1 (`v5_Submitted.tex:474-520`).

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

open Filter
open scoped Topology

/-! ### 1. Cardinality of `ℙ^m(ℤ / p^n ℤ)` and surjectivity of `projRedPrimePow` -/

/-- Affine lifting `S̄ ⊆ R^{m+1}` of a subset `Sbar ⊆ ℙ^m(R)`, consisting of unit-entry tuples whose
projective class lies in `Sbar` (`v5_Submitted.tex:496-498`). -/
def barAffineLifting {R : Type*} [CommRing R] {m : ℕ} (Sbar : Set (RingProj R m)) :
    Set (Fin (m + 1) → R) :=
  {x | ∃ hx : HasUnitCoord x, ringProjMk x hx ∈ Sbar}

theorem barAffineLifting_def {R : Type*} [CommRing R] {m : ℕ} (Sbar : Set (RingProj R m)) :
    barAffineLifting Sbar = {x | ∃ hx : HasUnitCoord x, ringProjMk x hx ∈ Sbar} :=
  rfl

@[simp]
theorem mem_barAffineLifting_iff {R : Type*} [CommRing R] {m : ℕ}
    {Sbar : Set (RingProj R m)} {x : Fin (m + 1) → R} :
    x ∈ barAffineLifting Sbar ↔ ∃ hx : HasUnitCoord x, ringProjMk x hx ∈ Sbar :=
  Iff.rfl

/-- `barAffineLifting Set.univ` is the set of all tuples with a unit coordinate. -/
@[simp]
theorem barAffineLifting_univ {R : Type*} [CommRing R] (m : ℕ) :
    barAffineLifting (Set.univ : Set (RingProj R m)) = {x | HasUnitCoord x} := by
  ext x
  simp

/-- The affine lifting of `Sbarᶜ` is the complement of `barAffineLifting Sbar` inside
`{x | HasUnitCoord x}`. -/
theorem barAffineLifting_compl {R : Type*} [CommRing R] {m : ℕ} (Sbar : Set (RingProj R m)) :
    barAffineLifting Sbarᶜ = {x | HasUnitCoord x} \ barAffineLifting Sbar := by
  ext x
  simp only [mem_barAffineLifting_iff, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_ofPred]
  constructor
  · rintro ⟨hx, hnot⟩
    exact ⟨hx, fun ⟨_, hmem⟩ ↦ hnot hmem⟩
  · rintro ⟨hx, hnot⟩
    exact ⟨hx, fun hmem ↦ hnot ⟨hx, hmem⟩⟩

private noncomputable def barAffineLiftingEquiv {R : Type*} [CommRing R] {m : ℕ}
    (Sbar : Set (RingProj R m)) : Rˣ × Sbar ≃ barAffineLifting Sbar := by
  classical
  let rep : Sbar → {x : Fin (m + 1) → R // HasUnitCoord x} := fun q ↦ Quotient.out q.1
  have hrep_mk : ∀ q : Sbar, ringProjMk (rep q).1 (rep q).2 = q.1 :=
    fun q ↦ Quotient.out_eq q.1
  have hex_unit : ∀ y : barAffineLifting Sbar, ∃ u : Rˣ,
      (⟨y.1, y.2.choose⟩ : {x : Fin (m + 1) → R // HasUnitCoord x}) =
        u • rep ⟨ringProjMk y.1 y.2.choose, y.2.choose_spec⟩ := by
    intro y
    let q : Sbar := ⟨ringProjMk y.1 y.2.choose, y.2.choose_spec⟩
    have hmk : ringProjMk y.1 y.2.choose = ringProjMk (rep q).1 (rep q).2 :=
      (hrep_mk q).symm
    obtain ⟨u, hu⟩ := (ringProjMk_eq_ringProjMk_iff y.2.choose (rep q).2).mp hmk
    exact ⟨u, Subtype.ext (funext hu)⟩
  refine
    { toFun := fun ⟨u, q⟩ ↦ ⟨(u • rep q).1, (u • rep q).2, ?_⟩
      invFun := fun y ↦
        ⟨(hex_unit y).choose, ⟨ringProjMk y.1 y.2.choose, y.2.choose_spec⟩⟩
      left_inv := fun ⟨u, q⟩ ↦ ?_
      right_inv := fun y ↦ ?_ }
  · have hmk : ringProjMk (u • rep q).1 (u • rep q).2 = ringProjMk (rep q).1 (rep q).2 :=
      (ringProjMk_eq_ringProjMk_iff (u • rep q).2 (rep q).2).mpr ⟨u, fun _ ↦ rfl⟩
    rw [hmk, hrep_mk q]
    exact q.2
  · dsimp only
    let y : barAffineLifting Sbar := ⟨(u • rep q).1, (u • rep q).2, by
      have hmk : ringProjMk (u • rep q).1 (u • rep q).2 = ringProjMk (rep q).1 (rep q).2 :=
        (ringProjMk_eq_ringProjMk_iff (u • rep q).2 (rep q).2).mpr ⟨u, fun _ ↦ rfl⟩
      rw [hmk, hrep_mk q]
      exact q.2⟩
    have hq_eq : (⟨ringProjMk y.1 y.2.choose, y.2.choose_spec⟩ : Sbar) = q := by
      apply Subtype.ext
      dsimp only [y]
      have hmk : ringProjMk (u • rep q).1 y.2.choose = ringProjMk (rep q).1 (rep q).2 :=
        (ringProjMk_eq_ringProjMk_iff y.2.choose (rep q).2).mpr ⟨u, fun _ ↦ rfl⟩
      exact hmk.trans (hrep_mk q)
    let u' : Rˣ := (hex_unit y).choose
    have hspec : (⟨y.1, y.2.choose⟩ : {x : Fin (m + 1) → R // HasUnitCoord x}) =
        u' • rep ⟨ringProjMk y.1 y.2.choose, y.2.choose_spec⟩ :=
      (hex_unit y).choose_spec
    have hu_smul : u' • rep q = u • rep q := by
      calc u' • rep q
          = u' • rep ⟨ringProjMk y.1 y.2.choose, y.2.choose_spec⟩ := by rw [← hq_eq]
        _ = ⟨y.1, y.2.choose⟩ := hspec.symm
        _ = u • rep q := rfl
    have hinv : (u⁻¹ * u') • rep q = rep q := by
      rw [mul_smul, hu_smul, inv_smul_smul]
    have hu_eq : u' = u :=
      (inv_mul_eq_one.mp ((units_smul_eq_self_iff (u⁻¹ * u') (rep q)).mp hinv)).symm
    exact Prod.ext hu_eq hq_eq
  · apply Subtype.ext
    dsimp only
    exact congr_arg Subtype.val (hex_unit y).choose_spec.symm

/-- `# S̄ = # Rˣ · # Sbar` for any `Sbar ⊆ ℙ^m(R)` (`v5_Submitted.tex:507`). -/
theorem natCard_barAffineLifting {R : Type*} [CommRing R] {m : ℕ} (Sbar : Set (RingProj R m)) :
    Nat.card (barAffineLifting Sbar) = Nat.card Rˣ * Nat.card Sbar := by
  rw [← Nat.card_prod]
  exact (Nat.card_congr (barAffineLiftingEquiv Sbar)).symm

/-- `# (ℤ / p^n ℤ)ˣ = p^{n-1} (p - 1)` for prime `p` and `n ≥ 1` (`v5_Submitted.tex:507`). -/
theorem natCard_units_zmod_prime_pow {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    Nat.card (ZMod (p ^ n))ˣ = p ^ (n - 1) * (p - 1) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]

private def nonUnitZModPrimePowEquiv {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    Fin (p ^ (n - 1)) ≃ {z : ZMod (p ^ n) // ¬ IsUnit z} := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hn_eq : p * p ^ (n - 1) = p ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  refine
    { toFun := fun k ↦ ⟨((p * k.1 : ℕ) : ZMod (p ^ n)), ?_⟩
      invFun := fun z ↦ ⟨z.1.val / p, ?_⟩
      left_inv := fun k ↦ ?_
      right_inv := fun z ↦ ?_ }
  · rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega), not_not]
    exact dvd_mul_right p k.1
  · rw [Nat.div_lt_iff_lt_mul hp.pos, mul_comm, hn_eq]
    exact ZMod.val_lt z.1
  · apply Fin.ext
    dsimp only
    have hlt : p * k.1 < p ^ n := by
      rw [← hn_eq]
      exact Nat.mul_lt_mul_of_pos_left k.2 hp.pos
    rw [ZMod.val_cast_of_lt hlt, Nat.mul_div_right k.1 hp.pos]
  · apply Subtype.ext
    dsimp only
    have hnot : ¬ IsUnit ((z.1.val : ℕ) : ZMod (p ^ n)) := by
      simpa [ZMod.natCast_zmod_val] using z.2
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega), not_not] at hnot
    rw [Nat.mul_div_cancel' hnot, ZMod.natCast_zmod_val]

/-- Number of tuples in `(ℤ / p^n ℤ)^{m+1}` having at least one unit entry (`v5_Submitted.tex:490`).
-/
theorem natCard_hasUnitCoord_zmod_prime_pow {m p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    Nat.card {x : Fin (m + 1) → ZMod (p ^ n) // HasUnitCoord x} =
      p ^ ((m + 1) * n) - p ^ ((m + 1) * (n - 1)) := by
  classical
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let eCompl : {x : Fin (m + 1) → ZMod (p ^ n) // ¬ HasUnitCoord x} ≃
      (Fin (m + 1) → Fin (p ^ (n - 1))) :=
    { toFun := fun x i ↦ (nonUnitZModPrimePowEquiv hp hn).symm ⟨x.1 i, fun hu ↦ x.2 ⟨i, hu⟩⟩
      invFun := fun f ↦ ⟨fun i ↦ (nonUnitZModPrimePowEquiv hp hn (f i)).1,
        fun ⟨i, hu⟩ ↦ (nonUnitZModPrimePowEquiv hp hn (f i)).2 hu⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun i ↦
        congr_arg Subtype.val ((nonUnitZModPrimePowEquiv hp hn).right_inv _)
      right_inv := fun f ↦ funext fun i ↦ (nonUnitZModPrimePowEquiv hp hn).left_inv (f i) }
  have hnot_card : Fintype.card {x : Fin (m + 1) → ZMod (p ^ n) // ¬ HasUnitCoord x} =
      p ^ ((m + 1) * (n - 1)) := by
    rw [Fintype.card_congr eCompl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul, mul_comm]
  have hsum := Fintype.card_congr (Equiv.sumCompl (fun x : Fin (m + 1) → ZMod (p ^ n) ↦
    HasUnitCoord x))
  rw [Fintype.card_sum, hnot_card, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    ← pow_mul, mul_comm n (m + 1)] at hsum
  rw [Nat.card_eq_fintype_card]
  omega

/-- Product identity `# ℙ^m(ℤ / p^n ℤ) · p^{n-1}(p - 1) = p^{(m+1)n} - p^{(m+1)(n-1)}`
(`v5_Submitted.tex:490`). -/
theorem natCard_ringProj_zmod_prime_pow_mul {m p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    Nat.card (RingProj (ZMod (p ^ n)) m) * (p ^ (n - 1) * (p - 1)) =
      p ^ ((m + 1) * n) - p ^ ((m + 1) * (n - 1)) := by
  have h1 := natCard_barAffineLifting (Set.univ : Set (RingProj (ZMod (p ^ n)) m))
  rw [barAffineLifting_univ, Nat.card_congr (Equiv.Set.univ _),
    natCard_units_zmod_prime_pow hp hn, mul_comm] at h1
  exact h1.symm.trans (natCard_hasUnitCoord_zmod_prime_pow hp hn)

/-- `# ℙ^m(ℤ / p^n ℤ) > 0` for prime `p` and `n ≥ 1`. -/
theorem natCard_ringProj_zmod_prime_pow_pos {m p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    0 < Nat.card (RingProj (ZMod (p ^ n)) m) := by
  have hlt : p ^ ((m + 1) * (n - 1)) < p ^ ((m + 1) * n) :=
    (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have hmul := natCard_ringProj_zmod_prime_pow_mul (m := m) hp hn
  by_contra h0
  simp only [not_lt, Nat.le_zero] at h0
  rw [h0, zero_mul] at hmul
  omega

/-- Every unit-entry tuple in `(ℤ / p^n ℤ)^{m+1}` (`m ≥ 1`, `n ≥ 1`) lifts to a coprime integer
tuple in `ℤ^{m+1}`. -/
theorem exists_gcd_eq_one_lift_zmod_prime_pow {m p n : ℕ} (hm : 1 ≤ m) (hp : p.Prime)
    (hn : 1 ≤ n) (x : Fin (m + 1) → ZMod (p ^ n)) (hx : HasUnitCoord x) :
    ∃ Q : Fin (m + 1) → ℤ, Finset.univ.gcd Q = 1 ∧
      ∀ i : Fin (m + 1), (Q i : ZMod (p ^ n)) = x i := by
  classical
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  obtain ⟨i₀, hi₀⟩ := hx
  let i₁ : Fin (m + 1) := if i₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hi₁_ne : i₁ ≠ i₀ := by
    by_cases h0 : i₀.1 = 0
    · simp only [i₁, h0, ↓reduceIte]
      intro heq
      have : 1 = i₀.1 := congr_arg Fin.val heq
      omega
    · simp only [i₁, h0, ↓reduceIte]
      intro heq
      have : 0 = i₀.1 := congr_arg Fin.val heq
      omega
  let a₀ : ℕ := (x i₀).val + p ^ n
  have ha₀_pos : 0 < a₀ := by
    have : 0 < p ^ n := pow_pos hp.pos n
    omega
  have hp_not_dvd_a₀ : ¬ (p ∣ a₀) := by
    intro hdvd
    have hp_pn : p ∣ p ^ n := dvd_pow_self p (by omega)
    have hp_val : p ∣ (x i₀).val := (Nat.dvd_add_left hp_pn).mp hdvd
    have hu : IsUnit (((x i₀).val : ℕ) : ZMod (p ^ n)) := by
      simpa [ZMod.natCast_zmod_val] using hi₀
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mp hu hp_val
  let b₀ : ℕ := (x i₁).val
  let k : ℕ := ∏ q ∈ a₀.primeFactors.filter (fun q ↦ ¬ (q ∣ b₀)), q
  let b₁ : ℕ := b₀ + k * p ^ n
  have hgcd_ab : Nat.gcd a₀ b₁ = 1 := by
    by_contra hne1
    obtain ⟨q, hq_prime, hq_dvd_gcd⟩ := Nat.exists_prime_and_dvd hne1
    have hq_a₀ : q ∣ a₀ := hq_dvd_gcd.trans (Nat.gcd_dvd_left a₀ b₁)
    have hq_b₁ : q ∣ b₁ := hq_dvd_gcd.trans (Nat.gcd_dvd_right a₀ b₁)
    have hqp : q ≠ p := fun h ↦ hp_not_dvd_a₀ (h ▸ hq_a₀)
    have hq_not_pn : ¬ (q ∣ p ^ n) := fun h ↦
      hqp ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (hq_prime.dvd_of_dvd_pow h))
    have hdvd_prod : ∀ s : Finset ℕ, q ∣ ∏ r ∈ s, r → ∃ r ∈ s, q ∣ r := by
      intro s hs
      induction s using Finset.induction with
      | empty =>
        rw [Finset.prod_empty] at hs
        exact (hq_prime.not_dvd_one hs).elim
      | @insert r s' hrs ih =>
        rw [Finset.prod_insert hrs] at hs
        rcases hq_prime.dvd_mul.mp hs with hqr | hqs
        · exact ⟨r, Finset.mem_insert_self r s', hqr⟩
        · obtain ⟨r', hr', hqr'⟩ := ih hqs
          exact ⟨r', Finset.mem_insert_of_mem hr', hqr'⟩
    by_cases hqb : q ∣ b₀
    · have hq_kpn : q ∣ k * p ^ n := (Nat.dvd_add_right hqb).mp hq_b₁
      have hq_k : q ∣ k := (hq_prime.dvd_mul.mp hq_kpn).resolve_right hq_not_pn
      obtain ⟨r, hr_mem, hqr⟩ := hdvd_prod _ hq_k
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hr_mem
      have hqr_eq : q = r := (Nat.prime_dvd_prime_iff_eq hq_prime hr_mem.1.1).mp hqr
      exact hr_mem.2 (hqr_eq ▸ hqb)
    · have hq_mem : q ∈ a₀.primeFactors.filter (fun r ↦ ¬ (r ∣ b₀)) :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq_prime, hq_a₀, ha₀_pos.ne'⟩, hqb⟩
      have hq_k : q ∣ k := Finset.dvd_prod_of_mem id hq_mem
      have hq_kpn : q ∣ k * p ^ n := dvd_mul_of_dvd_left hq_k (p ^ n)
      exact hqb ((Nat.dvd_add_left hq_kpn).mp hq_b₁)
  let Q : Fin (m + 1) → ℤ := fun j ↦
    if j = i₀ then (a₀ : ℤ) else if j = i₁ then (b₁ : ℤ) else ((x j).val : ℤ)
  refine ⟨Q, ?_, fun j ↦ ?_⟩
  · let d : ℤ := Finset.univ.gcd Q
    have hd_nonneg : 0 ≤ d := by
      by_contra hneg
      push Not at hneg
      have hd_norm : normalize d = d := Finset.normalize_gcd
      rw [Int.normalize_of_nonpos hneg.le] at hd_norm
      omega
    have hd_a₀ : d.natAbs ∣ a₀ := by
      have h1 : d ∣ Q i₀ := Finset.gcd_dvd (Finset.mem_univ i₀)
      simpa [Q] using Int.natAbs_dvd_natAbs.mpr h1
    have hd_b₁ : d.natAbs ∣ b₁ := by
      have h1 : d ∣ Q i₁ := Finset.gcd_dvd (Finset.mem_univ i₁)
      simpa [Q, hi₁_ne] using Int.natAbs_dvd_natAbs.mpr h1
    have hd_one : d.natAbs ∣ 1 := hgcd_ab ▸ Nat.dvd_gcd hd_a₀ hd_b₁
    have hd_eq : d.natAbs = 1 := Nat.eq_one_of_dvd_one hd_one
    have hd_cast : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd_nonneg
    omega
  · dsimp only [Q]
    by_cases hj0 : j = i₀
    · subst hj0
      simp only [↓reduceIte, Int.cast_natCast]
      simp only [a₀, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
    · simp only [hj0, ↓reduceIte]
      by_cases hj1 : j = i₁
      · subst hj1
        simp only [↓reduceIte, Int.cast_natCast]
        simp only [b₁, b₀, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
          ZMod.natCast_self, mul_zero, add_zero]
      · simp only [hj1, ↓reduceIte, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- The prime-power reduction map `projRedPrimePow : ℙ^m(ℚ) → ℙ^m(ℤ / p^n ℤ)` is surjective for
`m ≥ 1` (`v5_Submitted.tex:485-488`). -/
theorem projRedPrimePow_surjective {m p n : ℕ} (hm : 1 ≤ m) (hp : p.Prime) :
    Function.Surjective (projRedPrimePow (m := m) (n := n) hp) := by
  intro y
  obtain ⟨⟨x, hx⟩, rfl⟩ := Quotient.exists_rep y
  change ∃ P : ProjSpaceQ m, projRedPrimePow (n := n) hp P = ringProjMk x hx
  by_cases hn0 : n = 0
  · subst hn0
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    let Q0 : Fin (m + 1) → ℤ := fun i ↦ if i.1 = 0 then 1 else 0
    have hQ0_ne : Q0 ≠ 0 := fun h0 ↦ by
      have := congr_fun h0 ⟨0, by omega⟩
      simp [Q0] at this
    refine ⟨Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ Q0) (intCast_comp_ne_zero hQ0_ne), ?_⟩
    rw [projRedPrimePow_def, ringProjMk_eq_ringProjMk_iff]
    exact ⟨1, fun _ ↦ Subsingleton.elim _ _⟩
  · obtain ⟨Q, hQgcd, hQx⟩ := exists_gcd_eq_one_lift_zmod_prime_pow hm hp (by omega) x hx
    refine ⟨Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ Q)
      (intCast_comp_ne_zero (ne_zero_of_gcd_eq_one hQgcd)), ?_⟩
    rw [projRedPrimePow_eq_of_gcd_eq_one hp hQgcd, ringProjMk_eq_ringProjMk_iff]
    exact ⟨1, fun i ↦ by simp [hQx i]⟩

/-! ### 2. Local condition sets and integral affine liftings -/

/-- Subset `{P ∈ ℙ^{2d+1}(ℚ) | P_{p^n} ∈ Sbar}` defined by a residue set `Sbar` modulo `p^n`
(`v5_Submitted.tex:487-488`). -/
def localConditionSet {d p n : ℕ} (hp : p.Prime)
    (Sbar : Set (RingProj (ZMod (p ^ n)) (2 * d + 1))) : Set (ProjCoeffSpace d) :=
  {P | projRedPrimePow (n := n) hp P ∈ Sbar}

theorem localConditionSet_def {d p n : ℕ} (hp : p.Prime)
    (Sbar : Set (RingProj (ZMod (p ^ n)) (2 * d + 1))) :
    localConditionSet hp Sbar = {P | projRedPrimePow (n := n) hp P ∈ Sbar} := rfl

@[simp]
theorem mem_localConditionSet_iff {d p n : ℕ} (hp : p.Prime)
    {Sbar : Set (RingProj (ZMod (p ^ n)) (2 * d + 1))} {P : ProjCoeffSpace d} :
    P ∈ localConditionSet hp Sbar ↔ projRedPrimePow (n := n) hp P ∈ Sbar := Iff.rfl

@[simp]
theorem localConditionSet_univ {d p n : ℕ} (hp : p.Prime) :
    localConditionSet hp (Set.univ : Set (RingProj (ZMod (p ^ n)) (2 * d + 1))) = Set.univ := by
  ext P; simp

@[simp]
theorem localConditionSet_compl {d p n : ℕ} (hp : p.Prime)
    (Sbar : Set (RingProj (ZMod (p ^ n)) (2 * d + 1))) :
    (localConditionSet hp Sbar)ᶜ = localConditionSet hp Sbarᶜ := by
  ext P; simp

/-- Predicate asserting that `Sp ⊆ ℙ^{2d+1}(ℚ)` is defined by a local condition modulo a positive
power of the prime `p` (`v5_Submitted.tex:487-488`). -/
def IsDefinedByLocalConditionAt (d p : ℕ) (Sp : Set (ProjCoeffSpace d)) : Prop :=
  ∃ hp : p.Prime, ∃ n : ℕ, 1 ≤ n ∧
    ∃ Sbar : Set (RingProj (ZMod (p ^ n)) (2 * d + 1)), Sp = localConditionSet hp Sbar

theorem isDefinedByLocalConditionAt_def (d p : ℕ) (Sp : Set (ProjCoeffSpace d)) :
    IsDefinedByLocalConditionAt d p Sp =
      (∃ hp : p.Prime, ∃ n : ℕ, 1 ≤ n ∧
        ∃ Sbar : Set (RingProj (ZMod (p ^ n)) (2 * d + 1)), Sp = localConditionSet hp Sbar) := rfl

/-- Extracts primality of `p` from `IsDefinedByLocalConditionAt d p Sp`. -/
theorem IsDefinedByLocalConditionAt.prime {d p : ℕ} {Sp : Set (ProjCoeffSpace d)}
    (h : IsDefinedByLocalConditionAt d p Sp) : p.Prime := h.choose

/-- `localConditionSet hp Sbar` is defined by a local condition at `p` for `n ≥ 1`. -/
theorem isDefinedByLocalConditionAt_localConditionSet {d p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (Sbar : Set (RingProj (ZMod (p ^ n)) (2 * d + 1))) :
    IsDefinedByLocalConditionAt d p (localConditionSet hp Sbar) := ⟨hp, n, hn, Sbar, rfl⟩

/-- `Set.univ ⊆ ℙ^{2d+1}(ℚ)` is defined by a local condition at every prime `p`. -/
theorem isDefinedByLocalConditionAt_univ (d : ℕ) {p : ℕ} (hp : p.Prime) :
    IsDefinedByLocalConditionAt d p Set.univ :=
  ⟨hp, 1, le_rfl, Set.univ, (localConditionSet_univ hp).symm⟩

/-- Complements preserve `IsDefinedByLocalConditionAt` (`v5_Submitted.tex:492-493, 576-577`). -/
theorem IsDefinedByLocalConditionAt.compl {d p : ℕ} {Sp : Set (ProjCoeffSpace d)}
    (h : IsDefinedByLocalConditionAt d p Sp) : IsDefinedByLocalConditionAt d p Spᶜ := by
  rcases h with ⟨hp, n, hn, Sbar, rfl⟩
  exact ⟨hp, n, hn, Sbarᶜ, localConditionSet_compl hp Sbar⟩

/-- Integral affine lifting `S_p ⊆ ℤ^{2d+2}` of `Sp ⊆ ℙ^{2d+1}(ℚ)` at `p`, consisting of integer
tuples with at least one entry not divisible by `p` whose rational projective class lies in `Sp`
(`v5_Submitted.tex:496-499`). -/
def affineLiftingAt (d p : ℕ) (Sp : Set (ProjCoeffSpace d)) : Set (Fin (2 * d + 2) → ℤ) :=
  {Q | ∃ h : ∃ i : Fin (2 * d + 2), ¬ ((p : ℤ) ∣ Q i),
    Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ Q)
      (intCast_comp_ne_zero fun h0 ↦ by obtain ⟨i, hi⟩ := h; simp [h0] at hi) ∈ Sp}

theorem affineLiftingAt_def (d p : ℕ) (Sp : Set (ProjCoeffSpace d)) :
    affineLiftingAt d p Sp =
      {Q | ∃ h : ∃ i : Fin (2 * d + 2), ¬ ((p : ℤ) ∣ Q i),
        Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ Q)
          (intCast_comp_ne_zero fun h0 ↦ by obtain ⟨i, hi⟩ := h; simp [h0] at hi) ∈ Sp} := rfl

@[simp]
theorem mem_affineLiftingAt_iff {d p : ℕ} {Sp : Set (ProjCoeffSpace d)}
    {Q : Fin (2 * d + 2) → ℤ} :
    Q ∈ affineLiftingAt d p Sp ↔
      ∃ h : ∃ i : Fin (2 * d + 2), ¬ ((p : ℤ) ∣ Q i),
        Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ Q)
          (intCast_comp_ne_zero fun h0 ↦ by obtain ⟨i, hi⟩ := h; simp [h0] at hi) ∈ Sp := Iff.rfl

/-- `affineLiftingAt` is monotone in `Sp`. -/
theorem affineLiftingAt_mono {d p : ℕ} {Sp₁ Sp₂ : Set (ProjCoeffSpace d)} (h : Sp₁ ⊆ Sp₂) :
    affineLiftingAt d p Sp₁ ⊆ affineLiftingAt d p Sp₂ := fun _ ⟨hnd, hmem⟩ ↦ ⟨hnd, h hmem⟩

/-- `affineLiftingAt d p Set.univ` consists of tuples not divisible by `p` in every coordinate
(`v5_Submitted.tex:545`). -/
@[simp]
theorem affineLiftingAt_univ (d p : ℕ) :
    affineLiftingAt d p Set.univ = {Q | ∃ i : Fin (2 * d + 2), ¬ ((p : ℤ) ∣ Q i)} := by
  ext Q; simp

/-- The affine lifting of `Spᶜ` is the set of tuples in `(affineLiftingAt d p Sp)ᶜ` having at least
one entry not divisible by `p` (`v5_Submitted.tex:578-579`). -/
theorem affineLiftingAt_compl (d p : ℕ) (Sp : Set (ProjCoeffSpace d)) :
    affineLiftingAt d p Spᶜ =
      {Q | ∃ i : Fin (2 * d + 2), ¬ ((p : ℤ) ∣ Q i)} \ affineLiftingAt d p Sp := by
  ext Q
  simp only [mem_affineLiftingAt_iff, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_ofPred]
  constructor
  · rintro ⟨h, hnot⟩
    exact ⟨h, fun ⟨_, hmem⟩ ↦ hnot hmem⟩
  · rintro ⟨h, hnot⟩
    exact ⟨h, fun hmem ↦ hnot ⟨h, hmem⟩⟩

private lemma isUnit_intCast_zmod_prime_pow_iff {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (z : ℤ) :
    IsUnit (z : ZMod (p ^ n)) ↔ ¬ ((p : ℤ) ∣ z) := by
  have hu : IsUnit (z : ZMod (p ^ n)) ↔ IsUnit ((z.natAbs : ℕ) : ZMod (p ^ n)) := by
    rcases Int.natAbs_eq z with hz | hz
    · conv_lhs => rw [hz]
      simp
    · conv_lhs => rw [hz]
      simp
  rw [hu, ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega), ← Int.ofNat_dvd_left]

/-- For every presentation `Sp = localConditionSet hp Sbar` (`n ≥ 1`), `affineLiftingAt d p Sp`
coincides with the mod-`p^n` preimage of `barAffineLifting Sbar` (`v5_Submitted.tex:499`). -/
theorem affineLiftingAt_localConditionSet {d p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (Sbar : Set (RingProj (ZMod (p ^ n)) (2 * d + 1))) :
    affineLiftingAt d p (localConditionSet hp Sbar) =
      {Q : Fin (2 * d + 2) → ℤ | (fun i ↦ (Q i : ZMod (p ^ n))) ∈ barAffineLifting Sbar} := by
  ext Q
  simp only [mem_affineLiftingAt_iff, mem_localConditionSet_iff, Set.mem_ofPred,
    mem_barAffineLifting_iff]
  have hunit_iff : HasUnitCoord (fun i ↦ (Q i : ZMod (p ^ n))) ↔
      ∃ i : Fin (2 * d + 2), ¬ ((p : ℤ) ∣ Q i) := by
    simp_rw [hasUnitCoord_iff, isUnit_intCast_zmod_prime_pow_iff hp hn]
  by_cases hnd : ∃ i : Fin (2 * d + 2), ¬ ((p : ℤ) ∣ Q i)
  · have hbar : HasUnitCoord (fun i ↦ (Q i : ZMod (p ^ n))) := hunit_iff.mpr hnd
    have ⟨i₀, hi₀⟩ := hnd
    have hQ0 : Q ≠ 0 := fun h0 ↦ hi₀ (by simp [h0])
    obtain ⟨Q', hQQ', hQ'gcd⟩ := Finset.univ.extract_gcd Q Finset.univ_nonempty
    let g : ℤ := Finset.univ.gcd Q
    have hg_ne : g ≠ 0 := fun hg0 ↦
      hi₀ (by rw [Finset.gcd_eq_zero_iff.mp hg0 i₀ (Finset.mem_univ i₀)]; exact dvd_zero _)
    have hp_not_g : ¬ ((p : ℤ) ∣ g) := fun hpg ↦
      hi₀ (hpg.trans (Finset.gcd_dvd (Finset.mem_univ i₀)))
    have hg_unit : IsUnit (g : ZMod (p ^ n)) :=
      (isUnit_intCast_zmod_prime_pow_iff hp hn g).mpr hp_not_g
    have hmk_Q : Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ Q) (intCast_comp_ne_zero hQ0) =
        Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ Q')
          (intCast_comp_ne_zero (ne_zero_of_gcd_eq_one hQ'gcd)) := by
      rw [Projectivization.mk_eq_mk_iff ℚ]
      refine ⟨Units.mk0 (g : ℚ) (Int.cast_ne_zero.mpr hg_ne), ?_⟩
      ext i
      have hi := hQQ' i (Finset.mem_univ i)
      simp only [Function.comp_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.val_mk0]
      exact_mod_cast hi.symm
    have hmk_bar : ringProjMk (fun i ↦ (Q i : ZMod (p ^ n))) hbar =
        ringProjMk (fun i ↦ (Q' i : ZMod (p ^ n)))
          (hasUnitCoord_zmod_prime_pow_of_gcd_eq_one hp hQ'gcd) := by
      rw [ringProjMk_eq_ringProjMk_iff]
      refine ⟨hg_unit.unit, fun i ↦ ?_⟩
      have hi := hQQ' i (Finset.mem_univ i)
      rw [IsUnit.unit_spec, hi]
      push_cast [g]
      rfl
    constructor
    · rintro ⟨_, hmem⟩
      refine ⟨hbar, ?_⟩
      rw [hmk_Q, projRedPrimePow_eq_of_gcd_eq_one hp hQ'gcd] at hmem
      rwa [hmk_bar]
    · rintro ⟨_, hmem⟩
      refine ⟨hnd, ?_⟩
      rw [hmk_Q, projRedPrimePow_eq_of_gcd_eq_one hp hQ'gcd, ← hmk_bar]
      exact hmem
  · constructor
    · rintro ⟨h, _⟩
      exact (hnd h).elim
    · rintro ⟨hbar, _⟩
      exact (hnd (hunit_iff.mp hbar)).elim

/-- Intersection of `affineLiftingAt d p (Sp p)` over all primes `p` equals `coprimeLift` of the
projective intersection (`v5_Submitted.tex:510-516`). -/
theorem biInter_affineLiftingAt_eq_coprimeLift (d : ℕ) (Sp : ℕ → Set (ProjCoeffSpace d)) :
    (⋂ p ∈ {p : ℕ | p.Prime}, affineLiftingAt d p (Sp p)) =
      coprimeLift (⋂ p ∈ {p : ℕ | p.Prime}, Sp p) := by
  ext Q
  simp only [Set.mem_iInter, Set.mem_ofPred, mem_affineLiftingAt_iff, mem_coprimeLift_iff]
  constructor
  · intro hall
    have hgcd : Finset.univ.gcd Q = 1 := by
      let g : ℤ := Finset.univ.gcd Q
      have hg_nonneg : 0 ≤ g := by
        by_contra hneg
        push Not at hneg
        have hg_norm : normalize g = g := Finset.normalize_gcd
        rw [Int.normalize_of_nonpos hneg.le] at hg_norm
        omega
      obtain ⟨hnd2, _⟩ := hall 2 Nat.prime_two
      obtain ⟨i₀, hi₀⟩ := hnd2
      have hg_ne : g ≠ 0 := fun hg0 ↦
        hi₀ (by rw [Finset.gcd_eq_zero_iff.mp hg0 i₀ (Finset.mem_univ i₀)]; exact dvd_zero _)
      have hnat_one : g.natAbs = 1 := by
        by_contra hne1
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
        obtain ⟨⟨i, hi⟩, _⟩ := hall p hp
        have hpg : (p : ℤ) ∣ g := by
          rw [← Int.natAbs_of_nonneg hg_nonneg]
          exact Int.ofNat_dvd.mpr hpdvd
        exact hi (hpg.trans (Finset.gcd_dvd (Finset.mem_univ i)))
      have hg_cast : (g.natAbs : ℤ) = g := Int.natAbs_of_nonneg hg_nonneg
      omega
    exact ⟨hgcd, fun p hp ↦ (hall p hp).2⟩
  · rintro ⟨hgcd, hmem⟩ p hp
    have hnd : ∃ i : Fin (2 * d + 2), ¬ ((p : ℤ) ∣ Q i) := by
      by_contra hall
      push Not at hall
      have hp1 : (p : ℤ) ∣ 1 := by
        rw [← hgcd]
        exact Finset.dvd_gcd fun i _ ↦ hall i
      have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hp1
      have hgt : 1 < p := hp.one_lt
      omega
    exact ⟨hnd, hmem p hp⟩

/-- `# S(r⃗) = 2 # 𝒮(r⃗)` for any family of local sets `Sp` (`v5_Submitted.tex:517-519`). -/
theorem intBoxCount_biInter_affineLiftingAt (d : ℕ) (Sp : ℕ → Set (ProjCoeffSpace d))
    (r : Fin (2 * d + 2) → ℝ) :
    intBoxCount (⋂ p ∈ {p : ℕ | p.Prime}, affineLiftingAt d p (Sp p)) r =
      2 * projBoxCount (⋂ p ∈ {p : ℕ | p.Prime}, Sp p) r := by
  rw [biInter_affineLiftingAt_eq_coprimeLift, two_mul_projBoxCount_eq_intBoxCount_coprimeLift]

/-! ### 3. Periodic integer-box counting, CRT, and local densities `π(𝒮_p)` and `π(S_p)` -/

private lemma card_Icc_zmod_bounds {M : ℕ} (hM : 1 ≤ M) (B : ℕ) (c : ZMod M) :
    (2 * B + 1) / M ≤ ((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (fun z : ℤ ↦ (z : ZMod M) = c)).card ∧
      ((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (fun z : ℤ ↦ (z : ZMod M) = c)).card ≤
        (2 * B + 1) / M + 1 := by
  classical
  have : NeZero M := ⟨by omega⟩
  let L : ℕ := 2 * B + 1
  let c' : ZMod M := c + (B : ZMod M)
  let R : Finset ℕ := (Finset.range L).filter fun k ↦ k % M = c'.val
  have hcard_eq : ((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (fun z : ℤ ↦ (z : ZMod M) = c)).card =
      R.card := by
    refine Finset.card_bij (fun z _ ↦ (z + (B : ℤ)).toNat) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_Icc] at hz
      have hz_nn : 0 ≤ z + (B : ℤ) := by omega
      have hcast_nat : (((z + (B : ℤ)).toNat : ℕ) : ℤ) = z + (B : ℤ) := Int.toNat_of_nonneg hz_nn
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hmod_z : (((z + (B : ℤ)).toNat : ℕ) : ZMod M) = c' := by
        have h1 : (((z + (B : ℤ)).toNat : ℕ) : ZMod M) = ((z + (B : ℤ) : ℤ) : ZMod M) := by
          exact_mod_cast congr_arg ((↑) : ℤ → ZMod M) hcast_nat
        rw [h1, Int.cast_add, Int.cast_natCast, hz.2]
      have hlt1 : (z + (B : ℤ)).toNat % M < M := Nat.mod_lt _ (by omega)
      have hlt2 : c'.val < M := ZMod.val_lt c'
      have hmod_eq : (((z + (B : ℤ)).toNat % M : ℕ) : ZMod M) = (c'.val : ZMod M) := by
        rw [ZMod.natCast_mod, hmod_z, ZMod.natCast_zmod_val]
      simpa [ZMod.val_cast_of_lt hlt1, ZMod.val_cast_of_lt hlt2] using
        congr_arg ZMod.val hmod_eq
    · intro z₁ hz₁ z₂ hz₂ heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hz₁ hz₂
      have h1 : (((z₁ + (B : ℤ)).toNat : ℕ) : ℤ) = z₁ + (B : ℤ) :=
        Int.toNat_of_nonneg (by omega)
      have h2 : (((z₂ + (B : ℤ)).toNat : ℕ) : ℤ) = z₂ + (B : ℤ) :=
        Int.toNat_of_nonneg (by omega)
      have h12 : (((z₁ + (B : ℤ)).toNat : ℕ) : ℤ) = (((z₂ + (B : ℤ)).toNat : ℕ) : ℤ) :=
        congr_arg Nat.cast heq
      omega
    · intro k hk
      simp only [R, Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨(k : ℤ) - (B : ℤ), ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hk_zmod : (k : ZMod M) = c' := by
        rw [← ZMod.natCast_mod k M, hk.2, ZMod.natCast_zmod_val]
      have hsub : (((k : ℤ) - (B : ℤ) : ℤ) : ZMod M) = (k : ZMod M) - (B : ZMod M) := by
        push_cast; rfl
      rw [hsub, hk_zmod]
      simp [c']
  rw [hcard_eq]
  constructor
  · have hsub : (Finset.range (L / M)).image (fun t ↦ M * t + c'.val) ⊆ R := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
      rw [Finset.mem_range] at ht
      have hlt_c : c'.val < M := ZMod.val_lt c'
      have hmul_le : M * (L / M) ≤ L := Nat.mul_div_le L M
      have ht_lt : M * t + c'.val < L := by
        have hstep : M * t + c'.val < M * (t + 1) := by nlinarith
        have hle2 : M * (t + 1) ≤ M * (L / M) := Nat.mul_le_mul_left M ht
        omega
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨ht_lt, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_c]⟩
    have hinj : Function.Injective (fun t : ℕ ↦ M * t + c'.val) := fun t₁ t₂ h ↦ by nlinarith
    calc L / M = (Finset.range (L / M)).card := (Finset.card_range _).symm
      _ = ((Finset.range (L / M)).image (fun t ↦ M * t + c'.val)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ R.card := Finset.card_le_card hsub
  · have hsub : R.image (fun k ↦ k / M) ⊆ Finset.range (L / M + 1) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_range]
      have hle : k / M ≤ L / M := Nat.div_le_div_right hk.1.le
      omega
    have hinj : Set.InjOn (fun k : ℕ ↦ k / M) R := by
      intro k₁ hk₁ k₂ hk₂ hdiv
      dsimp only at hdiv
      simp only [Finset.mem_coe, R, Finset.mem_filter] at hk₁ hk₂
      calc k₁ = M * (k₁ / M) + k₁ % M := (Nat.div_add_mod k₁ M).symm
        _ = M * (k₂ / M) + k₂ % M := by rw [hdiv, hk₁.2, hk₂.2]
        _ = k₂ := Nat.div_add_mod k₂ M
    calc R.card = (R.image (fun k ↦ k / M)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (L / M + 1)).card := Finset.card_le_card hsub
      _ = L / M + 1 := Finset.card_range _

private lemma tendsto_card_Icc_zmod_div {M : ℕ} (hM : 1 ≤ M) (c : ZMod M) :
    Tendsto (fun t : ℝ ↦
        (((Finset.Icc (-(⌊t⌋₊ : ℤ)) (⌊t⌋₊ : ℤ)).filter
          (fun z : ℤ ↦ (z : ZMod M) = c)).card : ℝ) / (2 * (⌊t⌋₊ : ℝ) + 1))
      Filter.atTop (𝓝 (1 / (M : ℝ))) := by
  have hinv0 : Tendsto (fun t : ℝ ↦ 1 / (2 * (⌊t⌋₊ : ℝ) + 1)) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Filter.eventually_gt_atTop (max 0 (1 / ε))] with t ht
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have htε : 1 / ε < t := lt_of_le_of_lt (le_max_right _ _) ht
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have hfl : t - 1 < (⌊t⌋₊ : ℝ) := Nat.sub_one_lt_floor t
    have hgt : t < 2 * (⌊t⌋₊ : ℝ) + 1 := by linarith
    calc 1 / (2 * (⌊t⌋₊ : ℝ) + 1) < 1 / t := one_div_lt_one_div_of_lt ht0 hgt
      _ < ε := (one_div_lt ht0 hε).mpr htε
  have hdiff : Tendsto (fun t : ℝ ↦
        (((Finset.Icc (-(⌊t⌋₊ : ℤ)) (⌊t⌋₊ : ℤ)).filter
          (fun z : ℤ ↦ (z : ZMod M) = c)).card : ℝ) / (2 * (⌊t⌋₊ : ℝ) + 1) - 1 / (M : ℝ))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hinv0
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t _
    let B : ℕ := ⌊t⌋₊
    let L : ℕ := 2 * B + 1
    let q : ℕ := L / M
    have hb := card_Icc_zmod_bounds hM B c
    have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hMq_le : (M : ℝ) * (q : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.mul_div_le L M
    have hL_lt : (L : ℝ) ≤ (M : ℝ) * (q : ℝ) + (M : ℝ) := by
      have hdiv : M * q + L % M = L := Nat.div_add_mod L M
      have hmod : L % M < M := Nat.mod_lt L (by omega)
      exact_mod_cast (show L ≤ M * q + M by omega)
    have hcard_ge : (q : ℝ) ≤ (((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
        (fun z : ℤ ↦ (z : ZMod M) = c)).card : ℝ) := by exact_mod_cast hb.1
    have hcard_le : (((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
        (fun z : ℤ ↦ (z : ZMod M) = c)).card : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hb.2
    have h2B : (2 * (⌊t⌋₊ : ℝ) + 1) = (L : ℝ) := by push_cast [L, B]; ring
    rw [Real.norm_eq_abs, h2B]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 : 1 / (M : ℝ) - 1 / (L : ℝ) ≤ (q : ℝ) / (L : ℝ) := by
        rw [div_sub_div _ _ hM_pos.ne' hL_pos.ne', div_le_div_iff₀ (mul_pos hM_pos hL_pos) hL_pos]
        nlinarith
      have h2 : (q : ℝ) / (L : ℝ) ≤ (((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
          (fun z : ℤ ↦ (z : ZMod M) = c)).card : ℝ) / (L : ℝ) := by gcongr
      linarith
    · have h1 : (((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
          (fun z : ℤ ↦ (z : ZMod M) = c)).card : ℝ) / (L : ℝ) ≤ ((q : ℝ) + 1) / (L : ℝ) := by
        gcongr
      have hqM : (q : ℝ) / (L : ℝ) ≤ 1 / (M : ℝ) := by
        rwa [div_le_div_iff₀ hL_pos hM_pos, one_mul, mul_comm]
      have h2 : ((q : ℝ) + 1) / (L : ℝ) ≤ 1 / (M : ℝ) + 1 / (L : ℝ) := by rw [add_div]; linarith
      linarith
  simpa using hdiff.add (tendsto_const_nhds (x := 1 / (M : ℝ)))

private lemma tendsto_prod_finset {α ι : Type*} {f : Filter α} (s : Finset ι)
    (g : ι → α → ℝ) (c : ι → ℝ) (h : ∀ i ∈ s, Tendsto (g i) f (𝓝 (c i))) :
    Tendsto (fun a ↦ ∏ i ∈ s, g i a) f (𝓝 (∏ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | @insert i₀ s' hi₀ ih =>
    simp_rw [Finset.prod_insert hi₀]
    exact (h i₀ (Finset.mem_insert_self i₀ s')).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {α ι : Type*} {f : Filter α} (s : Finset ι)
    (g : ι → α → ℝ) (c : ι → ℝ) (h : ∀ i ∈ s, Tendsto (g i) f (𝓝 (c i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, g i a) f (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | @insert i₀ s' hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]
    exact (h i₀ (Finset.mem_insert_self i₀ s')).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Every mod-`M` periodic subset `{Q ∈ ℤ^{2d+2} | (Q mod M) ∈ T}` (`M ≥ 1`) has affine box density
`# T / M^{2d+2}`. -/
theorem hasAffineBoxDensity_zmod_preimage (d : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (T : Set (Fin (2 * d + 2) → ZMod M)) :
    HasAffineBoxDensity d {Q : Fin (2 * d + 2) → ℤ | (fun i ↦ (Q i : ZMod M)) ∈ T}
      ((Nat.card T : ℝ) / (M : ℝ) ^ (2 * d + 2)) := by
  classical
  have : NeZero M := ⟨by omega⟩
  have hsingle : ∀ x : Fin (2 * d + 2) → ZMod M,
      Tendsto (affineBoxRatio d {Q : Fin (2 * d + 2) → ℤ | (fun i ↦ (Q i : ZMod M)) = x})
        (boxFilter (2 * d + 2)) (𝓝 (1 / (M : ℝ) ^ (2 * d + 2))) := by
    intro x
    have hprod : Tendsto (fun r : Fin (2 * d + 2) → ℝ ↦
        ∏ i : Fin (2 * d + 2),
          (((Finset.Icc (-(⌊r i⌋₊ : ℤ)) (⌊r i⌋₊ : ℤ)).filter
            (fun z : ℤ ↦ (z : ZMod M) = x i)).card : ℝ) / (2 * (⌊r i⌋₊ : ℝ) + 1))
        (boxFilter (2 * d + 2)) (𝓝 (∏ _i : Fin (2 * d + 2), (1 / (M : ℝ)))) :=
      tendsto_prod_finset Finset.univ _ _ fun i _ ↦
        (tendsto_card_Icc_zmod_div hM (x i)).comp (by rw [boxFilter_def]; exact tendsto_eval_pi _ i)
    have hlim : (∏ _i : Fin (2 * d + 2), (1 / (M : ℝ))) = 1 / (M : ℝ) ^ (2 * d + 2) := by
      simp [one_div]
    rw [hlim] at hprod
    refine hprod.congr' ?_
    rw [Filter.EventuallyEq, eventually_boxFilter_iff (by omega)]
    refine ⟨0, fun r hr ↦ ?_⟩
    let F : Fin (2 * d + 2) → Finset ℤ := fun i ↦
      (Finset.Icc (-(⌊r i⌋₊ : ℤ)) (⌊r i⌋₊ : ℤ)).filter fun z : ℤ ↦ (z : ZMod M) = x i
    have hslice : intBoxSlice {Q : Fin (2 * d + 2) → ℤ | (fun i ↦ (Q i : ZMod M)) = x} r =
        (Fintype.piFinset F : Set (Fin (2 * d + 2) → ℤ)) := by
      ext Q
      simp only [mem_intBoxSlice_iff, Set.mem_ofPred, Finset.mem_coe, Fintype.mem_piFinset, F,
        Finset.mem_filter, abs_intCast_le_iff_mem_Icc (hr _), funext_iff]
      exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h2 i, h1 i⟩, fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ (h i).1⟩⟩
    have hcnt : (intBoxCount {Q : Fin (2 * d + 2) → ℤ | (fun i ↦ (Q i : ZMod M)) = x} r : ℝ) =
        ∏ i : Fin (2 * d + 2), ((F i).card : ℝ) := by
      rw [intBoxCount_def, hslice, Nat.card_coe_set_eq, Set.ncard_coe_finset,
        Fintype.card_piFinset, Nat.cast_prod]
    have hbox : (boxCount r : ℝ) = ∏ i : Fin (2 * d + 2), (2 * (⌊r i⌋₊ : ℝ) + 1) := by
      rw [boxCount_eq_prod hr, Nat.cast_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by push_cast; rfl
    rw [affineBoxRatio_def, hcnt, hbox, ← Finset.prod_div_distrib]
  let TF : Finset (Fin (2 * d + 2) → ZMod M) := T.toFinset
  have hsum : Tendsto (fun r : Fin (2 * d + 2) → ℝ ↦
      ∑ x ∈ TF, affineBoxRatio d {Q : Fin (2 * d + 2) → ℤ | (fun i ↦ (Q i : ZMod M)) = x} r)
      (boxFilter (2 * d + 2)) (𝓝 (∑ _x ∈ TF, (1 / (M : ℝ) ^ (2 * d + 2)))) :=
    tendsto_sum_finset TF _ _ fun x _ ↦ hsingle x
  have hsum_lim : (∑ _x ∈ TF, (1 / (M : ℝ) ^ (2 * d + 2))) =
      (Nat.card T : ℝ) / (M : ℝ) ^ (2 * d + 2) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    congr 1
    exact_mod_cast (Set.toFinset_card T).trans Nat.card_eq_fintype_card.symm
  rw [hsum_lim] at hsum
  rw [hasAffineBoxDensity_def]
  refine hsum.congr' ?_
  rw [Filter.EventuallyEq, eventually_boxFilter_iff (by omega)]
  refine ⟨0, fun r _ ↦ ?_⟩
  simp_rw [affineBoxRatio_def, ← Finset.sum_div]
  congr 1
  let hfinT := finite_intBoxSlice {Q : Fin (2 * d + 2) → ℤ | (fun i ↦ (Q i : ZMod M)) ∈ T} r
  let hfinX := fun x : Fin (2 * d + 2) → ZMod M ↦
    finite_intBoxSlice {Q : Fin (2 * d + 2) → ℤ | (fun i ↦ (Q i : ZMod M)) = x} r
  let BFin : Finset (Fin (2 * d + 2) → ℤ) := hfinT.toFinset
  let fiber : (Fin (2 * d + 2) → ZMod M) → Finset (Fin (2 * d + 2) → ℤ) :=
    fun x ↦ (hfinX x).toFinset
  have hbiUnion : BFin = TF.biUnion fiber := by
    ext Q
    simp only [BFin, fiber, TF, Set.Finite.mem_toFinset, Set.mem_toFinset, Finset.mem_biUnion,
      mem_intBoxSlice_iff, Set.mem_ofPred]
    exact ⟨fun ⟨hT, hbox⟩ ↦ ⟨fun i ↦ (Q i : ZMod M), hT, rfl, hbox⟩,
      fun ⟨_, hxT, hQx, hbox⟩ ↦ ⟨hQx ▸ hxT, hbox⟩⟩
  have hdisj : (TF : Set (Fin (2 * d + 2) → ZMod M)).PairwiseDisjoint fiber := by
    intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun Q hQx hQy ↦ hxy ?_
    simp only [fiber, Set.Finite.mem_toFinset, mem_intBoxSlice_iff, Set.mem_ofPred] at hQx hQy
    exact hQx.1.symm.trans hQy.1
  have hnat_sum : intBoxCount {Q : Fin (2 * d + 2) → ℤ | (fun i ↦ (Q i : ZMod M)) ∈ T} r =
      ∑ x ∈ TF, intBoxCount {Q : Fin (2 * d + 2) → ℤ | (fun i ↦ (Q i : ZMod M)) = x} r := by
    have hc1 : BFin.card =
        intBoxCount {Q : Fin (2 * d + 2) → ℤ | (fun i ↦ (Q i : ZMod M)) ∈ T} r := by
      rw [intBoxCount_def, ← hfinT.coe_toFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hc2 : ∀ x, (fiber x).card =
        intBoxCount {Q : Fin (2 * d + 2) → ℤ | (fun i ↦ (Q i : ZMod M)) = x} r := fun x ↦ by
      rw [intBoxCount_def, ← (hfinX x).coe_toFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [← hc1, hbiUnion, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun x _ ↦ hc2 x
  exact_mod_cast hnat_sum.symm

/-- Local projective density `π(𝒮_p) = # S̄_p / # ℙ^{2d+1}(ℤ / p^{n_p} ℤ)` of a subset defined by
a local condition at `p`, and `0` otherwise (`v5_Submitted.tex:489-491`). -/
noncomputable def localProjDensity (d p : ℕ) (Sp : Set (ProjCoeffSpace d)) : ℝ := by
  classical
  exact if h : IsDefinedByLocalConditionAt d p Sp then
    (Nat.card h.choose_spec.choose_spec.2.choose : ℝ) /
      (Nat.card (RingProj (ZMod (p ^ h.choose_spec.choose)) (2 * d + 1)) : ℝ)
  else 0

theorem localProjDensity_def (d p : ℕ) (Sp : Set (ProjCoeffSpace d)) :
    localProjDensity d p Sp = by
      classical
      exact if h : IsDefinedByLocalConditionAt d p Sp then
        (Nat.card h.choose_spec.choose_spec.2.choose : ℝ) /
          (Nat.card (RingProj (ZMod (p ^ h.choose_spec.choose)) (2 * d + 1)) : ℝ)
      else 0 := rfl

/-- Local affine density `π(S_p) = # S̄_p / p^{(2d+2) n_p}` of the affine lifting at `p`, and `0`
otherwise (`v5_Submitted.tex:500-502`). -/
noncomputable def localAffineDensity (d p : ℕ) (Sp : Set (ProjCoeffSpace d)) : ℝ := by
  classical
  exact if h : IsDefinedByLocalConditionAt d p Sp then
    (Nat.card (barAffineLifting h.choose_spec.choose_spec.2.choose) : ℝ) /
      ((p ^ h.choose_spec.choose : ℕ) : ℝ) ^ (2 * d + 2)
  else 0

theorem localAffineDensity_def (d p : ℕ) (Sp : Set (ProjCoeffSpace d)) :
    localAffineDensity d p Sp = by
      classical
      exact if h : IsDefinedByLocalConditionAt d p Sp then
        (Nat.card (barAffineLifting h.choose_spec.choose_spec.2.choose) : ℝ) /
          ((p ^ h.choose_spec.choose : ℕ) : ℝ) ^ (2 * d + 2)
      else 0 := rfl

private lemma barAffineRatio_eq_mul_projRatio {d p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (Sbar : Set (RingProj (ZMod (p ^ n)) (2 * d + 1))) :
    (Nat.card (barAffineLifting Sbar) : ℝ) / ((p ^ n : ℕ) : ℝ) ^ (2 * d + 2) =
      (1 - 1 / (p : ℝ) ^ (2 * d + 2)) *
        ((Nat.card Sbar : ℝ) / (Nat.card (RingProj (ZMod (p ^ n)) (2 * d + 1)) : ℝ)) := by
  have hcard_bar := natCard_barAffineLifting Sbar
  rw [natCard_units_zmod_prime_pow hp hn] at hcard_bar
  have hcard_proj := natCard_ringProj_zmod_prime_pow_mul (m := 2 * d + 1) hp hn
  have hproj_pos : (0 : ℝ) < (Nat.card (RingProj (ZMod (p ^ n)) (2 * d + 1)) : ℝ) :=
    Nat.cast_pos.mpr (natCard_ringProj_zmod_prime_pow_pos hp hn)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpn_pos : (0 : ℝ) < ((p ^ n : ℕ) : ℝ) ^ (2 * d + 2) :=
    pow_pos (Nat.cast_pos.mpr (pow_pos hp.pos n)) _
  have hle_pow : p ^ ((2 * d + 2) * (n - 1)) ≤ p ^ ((2 * d + 2) * n) :=
    Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_left (2 * d + 2) (by omega))
  have hcast_proj : (Nat.card (RingProj (ZMod (p ^ n)) (2 * d + 1)) : ℝ) *
      ((p ^ (n - 1) * (p - 1) : ℕ) : ℝ) =
      ((p ^ ((2 * d + 2) * n) : ℕ) : ℝ) - ((p ^ ((2 * d + 2) * (n - 1)) : ℕ) : ℝ) := by
    have h1 : ((Nat.card (RingProj (ZMod (p ^ n)) (2 * d + 1)) *
        (p ^ (n - 1) * (p - 1)) : ℕ) : ℝ) =
        ((p ^ ((2 * d + 2) * n) - p ^ ((2 * d + 2) * (n - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hcard_proj
    rwa [Nat.cast_mul, Nat.cast_sub hle_pow] at h1
  have hcast_bar : (Nat.card (barAffineLifting Sbar) : ℝ) =
      ((p ^ (n - 1) * (p - 1) : ℕ) : ℝ) * (Nat.card Sbar : ℝ) := by
    exact_mod_cast hcard_bar
  have hdiff_pow :
      (((p ^ ((2 * d + 2) * n) : ℕ) : ℝ) - ((p ^ ((2 * d + 2) * (n - 1)) : ℕ) : ℝ)) /
        ((p ^ n : ℕ) : ℝ) ^ (2 * d + 2) = 1 - 1 / (p : ℝ) ^ (2 * d + 2) := by
    have h1 : ((p ^ ((2 * d + 2) * n) : ℕ) : ℝ) = (p : ℝ) ^ ((2 * d + 2) * n) := by
      push_cast; rfl
    have h2 : ((p ^ ((2 * d + 2) * (n - 1)) : ℕ) : ℝ) =
        (p : ℝ) ^ ((2 * d + 2) * (n - 1)) := by
      push_cast; rfl
    have h3 : ((p ^ n : ℕ) : ℝ) ^ (2 * d + 2) = (p : ℝ) ^ ((2 * d + 2) * n) := by
      rw [Nat.cast_pow, ← pow_mul, mul_comm]
    have h4 : (p : ℝ) ^ ((2 * d + 2) * n) =
        (p : ℝ) ^ ((2 * d + 2) * (n - 1)) * (p : ℝ) ^ (2 * d + 2) := by
      rw [← pow_add]
      congr 1
      have : (2 * d + 2) * (n - 1) + (2 * d + 2) = (2 * d + 2) * (n - 1 + 1) := by ring
      rw [this, Nat.sub_add_cancel hn]
    rw [h1, h2, h3, h4]
    have hp1 : (p : ℝ) ^ ((2 * d + 2) * (n - 1)) ≠ 0 := by positivity
    have hp2 : (p : ℝ) ^ (2 * d + 2) ≠ 0 := by positivity
    field_simp [hp1, hp2]
  rw [hcast_bar, ← hdiff_pow, ← hcast_proj]
  field_simp [hproj_pos.ne', hpn_pos.ne']

/-- The affine lifting `affineLiftingAt d p Sp` has affine box density `localAffineDensity d p Sp`
(`v5_Submitted.tex:504-506`). -/
theorem hasAffineBoxDensity_affineLiftingAt {d p : ℕ} {Sp : Set (ProjCoeffSpace d)}
    (h : IsDefinedByLocalConditionAt d p Sp) :
    HasAffineBoxDensity d (affineLiftingAt d p Sp) (localAffineDensity d p Sp) := by
  classical
  have hp : p.Prime := h.choose
  let n : ℕ := h.choose_spec.choose
  have hn : 1 ≤ n := h.choose_spec.choose_spec.1
  let Sbar := h.choose_spec.choose_spec.2.choose
  have hSp : Sp = localConditionSet hp Sbar := h.choose_spec.choose_spec.2.choose_spec
  have hdef : localAffineDensity d p Sp =
      (Nat.card (barAffineLifting Sbar) : ℝ) / ((p ^ n : ℕ) : ℝ) ^ (2 * d + 2) := by
    unfold localAffineDensity
    simp only [h, ↓reduceDIte]
    rfl
  have hset : affineLiftingAt d p Sp =
      {Q : Fin (2 * d + 2) → ℤ | (fun i ↦ (Q i : ZMod (p ^ n))) ∈ barAffineLifting Sbar} :=
    (congr_arg (affineLiftingAt d p) hSp).trans (affineLiftingAt_localConditionSet hp hn Sbar)
  have hM : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
  rw [hdef, hset]
  exact hasAffineBoxDensity_zmod_preimage d hM (barAffineLifting Sbar)

/-- Presentation-independent formula `π(S_p) = # S̄_p / p^{(2d+2) n}` for any `(n ≥ 1, Sbar)`
defining `Sp` (`v5_Submitted.tex:500-502`). -/
theorem localAffineDensity_localConditionSet {d p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (Sbar : Set (RingProj (ZMod (p ^ n)) (2 * d + 1))) :
    localAffineDensity d p (localConditionSet hp Sbar) =
      (Nat.card (barAffineLifting Sbar) : ℝ) / ((p ^ n : ℕ) : ℝ) ^ (2 * d + 2) := by
  have hdef := isDefinedByLocalConditionAt_localConditionSet (d := d) hp hn Sbar
  have h1 := hasAffineBoxDensity_affineLiftingAt hdef
  have hM : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
  have h2 : HasAffineBoxDensity d (affineLiftingAt d p (localConditionSet hp Sbar))
      ((Nat.card (barAffineLifting Sbar) : ℝ) / ((p ^ n : ℕ) : ℝ) ^ (2 * d + 2)) := by
    rw [affineLiftingAt_localConditionSet hp hn Sbar]
    exact hasAffineBoxDensity_zmod_preimage d hM (barAffineLifting Sbar)
  exact tendsto_nhds_unique h1 h2

/-- Relation `π(S_p) = (1 - 1 / p^{2d+2}) π(𝒮_p)` (`v5_Submitted.tex:508`).
-/
theorem localAffineDensity_eq_mul_localProjDensity (d p : ℕ) (Sp : Set (ProjCoeffSpace d)) :
    localAffineDensity d p Sp =
      (1 - 1 / (p : ℝ) ^ (2 * d + 2)) * localProjDensity d p Sp := by
  classical
  by_cases h : IsDefinedByLocalConditionAt d p Sp
  · unfold localAffineDensity localProjDensity
    simp only [h, ↓reduceDIte]
    exact barAffineRatio_eq_mul_projRatio h.choose h.choose_spec.choose_spec.1
      h.choose_spec.choose_spec.2.choose
  · unfold localAffineDensity localProjDensity
    simp only [h, ↓reduceDIte, mul_zero]

/-- Relation `π(𝒮_p) = π(S_p) / (1 - p^{-(2d+2)})` (`v5_Submitted.tex:508`).
-/
theorem localProjDensity_eq_div {d p : ℕ} {Sp : Set (ProjCoeffSpace d)}
    (h : IsDefinedByLocalConditionAt d p Sp) :
    localProjDensity d p Sp =
      localAffineDensity d p Sp / (1 - (p : ℝ) ^ (-((2 * d + 2 : ℕ) : ℤ))) := by
  have hp : p.Prime := h.prime
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpow_gt : (1 : ℝ) < (p : ℝ) ^ (2 * d + 2) := one_lt_pow₀ hp1 (by omega)
  have hfac_pos : 0 < 1 - 1 / (p : ℝ) ^ (2 * d + 2) := by
    have : 1 / (p : ℝ) ^ (2 * d + 2) < 1 := (div_lt_one (by positivity)).mpr hpow_gt
    linarith
  have hzpow : (p : ℝ) ^ (-((2 * d + 2 : ℕ) : ℤ)) = 1 / (p : ℝ) ^ (2 * d + 2) := by
    rw [zpow_neg, zpow_natCast, one_div]
  rw [hzpow, localAffineDensity_eq_mul_localProjDensity,
    mul_div_cancel_left₀ _ hfac_pos.ne']

/-- Presentation-independent formula `π(𝒮_p) = # Sbar / # ℙ^{2d+1}(ℤ / p^n ℤ)` for any
`(n ≥ 1, Sbar)` defining `Sp` (`v5_Submitted.tex:489-491`). -/
theorem localProjDensity_localConditionSet {d p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (Sbar : Set (RingProj (ZMod (p ^ n)) (2 * d + 1))) :
    localProjDensity d p (localConditionSet hp Sbar) =
      (Nat.card Sbar : ℝ) / (Nat.card (RingProj (ZMod (p ^ n)) (2 * d + 1)) : ℝ) := by
  have hmul := localAffineDensity_eq_mul_localProjDensity d p (localConditionSet hp Sbar)
  rw [localAffineDensity_localConditionSet hp hn Sbar,
    barAffineRatio_eq_mul_projRatio hp hn Sbar] at hmul
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpow_gt : (1 : ℝ) < (p : ℝ) ^ (2 * d + 2) := one_lt_pow₀ hp1 (by omega)
  have hfac_ne : (1 - 1 / (p : ℝ) ^ (2 * d + 2)) ≠ 0 := by
    have : 1 / (p : ℝ) ^ (2 * d + 2) < 1 := (div_lt_one (by positivity)).mpr hpow_gt
    linarith
  exact mul_left_cancel₀ hfac_ne hmul.symm

/-- `0 ≤ π(𝒮_p) ≤ 1` for every `Sp` (`v5_Submitted.tex:601`). -/
theorem localProjDensity_mem_Icc (d p : ℕ) (Sp : Set (ProjCoeffSpace d)) :
    0 ≤ localProjDensity d p Sp ∧ localProjDensity d p Sp ≤ 1 := by
  classical
  by_cases h : IsDefinedByLocalConditionAt d p Sp
  · rcases h with ⟨hp, n, hn, Sbar, rfl⟩
    rw [localProjDensity_localConditionSet hp hn Sbar]
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
    have hle : Nat.card Sbar ≤ Nat.card (RingProj (ZMod (p ^ n)) (2 * d + 1)) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_le _
    exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hle) (Nat.cast_nonneg _)⟩
  · have h0 : localProjDensity d p Sp = 0 := by unfold localProjDensity; simp only [h, ↓reduceDIte]
    rw [h0]
    exact ⟨le_rfl, zero_le_one⟩

/-- `0 ≤ π(S_p) ≤ 1` for every `Sp` (`v5_Submitted.tex:601-602`). -/
theorem localAffineDensity_mem_Icc (d p : ℕ) (Sp : Set (ProjCoeffSpace d)) :
    0 ≤ localAffineDensity d p Sp ∧ localAffineDensity d p Sp ≤ 1 := by
  classical
  by_cases h : IsDefinedByLocalConditionAt d p Sp
  · rcases h with ⟨hp, n, hn, Sbar, rfl⟩
    rw [localAffineDensity_localConditionSet hp hn Sbar]
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
    have hle : Nat.card (barAffineLifting Sbar) ≤ (p ^ n) ^ (2 * d + 2) := by
      calc Nat.card (barAffineLifting Sbar)
          = Fintype.card (barAffineLifting Sbar) := Nat.card_eq_fintype_card
        _ ≤ Fintype.card (Fin (2 * d + 2) → ZMod (p ^ n)) := Fintype.card_subtype_le _
        _ = (p ^ n) ^ (2 * d + 2) := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hle) (by positivity)⟩
  · have h0 : localAffineDensity d p Sp = 0 := by
      unfold localAffineDensity; simp only [h, ↓reduceDIte]
    rw [h0]
    exact ⟨le_rfl, zero_le_one⟩

/-- `π(ℙ^{2d+1}(ℚ)) = 1` and `π(S_p) = 1 - 1 / p^{2d+2}` for `Sp = Set.univ` at prime `p`
(`v5_Submitted.tex:542-551`). -/
theorem localProjDensity_univ (d : ℕ) {p : ℕ} (hp : p.Prime) :
    localProjDensity d p Set.univ = 1 ∧
      localAffineDensity d p Set.univ = 1 - 1 / (p : ℝ) ^ (2 * d + 2) := by
  have hproj : localProjDensity d p Set.univ = 1 := by
    rw [← localConditionSet_univ (d := d) (n := 1) hp,
      localProjDensity_localConditionSet hp le_rfl Set.univ,
      Nat.card_congr (Equiv.Set.univ _)]
    have hpos := natCard_ringProj_zmod_prime_pow_pos (m := 2 * d + 1) hp le_rfl
    exact div_self (Nat.cast_ne_zero.mpr hpos.ne')
  refine ⟨hproj, ?_⟩
  rw [localAffineDensity_eq_mul_localProjDensity, hproj, mul_one]

/-- `π(𝒮_pᶜ) = 1 - π(𝒮_p)` when `𝒮_p` is defined by a local condition at `p`
(`v5_Submitted.tex:493`). -/
theorem localProjDensity_compl {d p : ℕ} {Sp : Set (ProjCoeffSpace d)}
    (h : IsDefinedByLocalConditionAt d p Sp) :
    localProjDensity d p Spᶜ = 1 - localProjDensity d p Sp := by
  classical
  rcases h with ⟨hp, n, hn, Sbar, rfl⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  rw [localConditionSet_compl hp Sbar, localProjDensity_localConditionSet hp hn Sbarᶜ,
    localProjDensity_localConditionSet hp hn Sbar]
  have hsum : Nat.card Sbar + Nat.card (Sbarᶜ : Set (RingProj (ZMod (p ^ n)) (2 * d + 1))) =
      Nat.card (RingProj (ZMod (p ^ n)) (2 * d + 1)) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hsc := Fintype.card_congr (Equiv.sumCompl (· ∈ Sbar))
    rwa [Fintype.card_sum] at hsc
  have hpos : (0 : ℝ) < (Nat.card (RingProj (ZMod (p ^ n)) (2 * d + 1)) : ℝ) :=
    Nat.cast_pos.mpr (natCard_ringProj_zmod_prime_pow_pos hp hn)
  have hcast : (Nat.card (Sbarᶜ : Set _) : ℝ) =
      (Nat.card (RingProj (ZMod (p ^ n)) (2 * d + 1)) : ℝ) - (Nat.card Sbar : ℝ) := by
    have : (Nat.card Sbar : ℝ) + (Nat.card (Sbarᶜ : Set _) : ℝ) =
        (Nat.card (RingProj (ZMod (p ^ n)) (2 * d + 1)) : ℝ) := by exact_mod_cast hsum
    linarith
  rw [hcast, sub_div, div_self hpos.ne']

private lemma exists_zmod_preimage_biInter_finset (N : ℕ) (P : Finset ℕ)
    (M : ℕ → ℕ) (T : ∀ p, Set (Fin N → ZMod (M p)))
    (hpos : ∀ p ∈ P, 1 ≤ M p)
    (hcop : (P : Set ℕ).Pairwise fun p q ↦ Nat.Coprime (M p) (M q)) :
    ∃ Tprod : Set (Fin N → ZMod (∏ p ∈ P, M p)),
      {Q : Fin N → ℤ | ∀ p ∈ P, (fun i ↦ (Q i : ZMod (M p))) ∈ T p} =
        {Q : Fin N → ℤ | (fun i ↦ (Q i : ZMod (∏ p ∈ P, M p))) ∈ Tprod} ∧
      (Nat.card Tprod : ℝ) / ((∏ p ∈ P, M p : ℕ) : ℝ) ^ N =
        ∏ p ∈ P, ((Nat.card (T p) : ℝ) / (M p : ℝ) ^ N) := by
  classical
  induction P using Finset.induction with
  | empty =>
    refine ⟨Set.univ, ?_, by simp [Nat.card_eq_fintype_card]⟩
    ext Q
    simp only [Set.mem_ofPred, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Set.mem_univ]
  | @insert p₀ P' hp₀ ih =>
    have hpos' : ∀ q ∈ P', 1 ≤ M q := fun q hq ↦ hpos q (Finset.mem_insert_of_mem hq)
    have hcop' : (P' : Set ℕ).Pairwise fun p q ↦ Nat.Coprime (M p) (M q) :=
      hcop.mono fun _ hq ↦ Finset.mem_insert_of_mem hq
    obtain ⟨Trest, hset_rest, hcard_rest⟩ := ih hpos' hcop'
    let M₀ : ℕ := M p₀
    let M₁ : ℕ := ∏ q ∈ P', M q
    have hM₀_pos : 1 ≤ M₀ := hpos p₀ (Finset.mem_insert_self p₀ P')
    have hM₁_pos : 1 ≤ M₁ := Nat.one_le_iff_ne_zero.mpr <|
      Finset.prod_ne_zero_iff.mpr fun q hq ↦ by have := hpos' q hq; omega
    have : NeZero M₀ := ⟨by omega⟩; have : NeZero M₁ := ⟨by omega⟩
    have : NeZero (M₀ * M₁) := ⟨by positivity⟩
    have hcop₀₁ : Nat.Coprime M₀ M₁ := Nat.Coprime.prod_right fun q hq ↦
      hcop (Finset.mem_insert_self p₀ P') (Finset.mem_insert_of_mem hq) (fun h ↦ hp₀ (h ▸ hq))
    let crt := ZMod.chineseRemainder hcop₀₁
    let vecCRT : (Fin N → ZMod (M₀ * M₁)) ≃ (Fin N → ZMod M₀) × (Fin N → ZMod M₁) :=
      { toFun := fun y ↦ (fun i ↦ (crt (y i)).1, fun i ↦ (crt (y i)).2)
        invFun := fun ⟨y₀, y₁⟩ i ↦ crt.symm (y₀ i, y₁ i)
        left_inv := fun y ↦ funext fun i ↦ crt.left_inv (y i)
        right_inv := fun ⟨y₀, y₁⟩ ↦ Prod.ext
          (funext fun i ↦ congr_arg Prod.fst (crt.right_inv (y₀ i, y₁ i)))
          (funext fun i ↦ congr_arg Prod.snd (crt.right_inv (y₀ i, y₁ i))) }
    let Tprod₀ : Set (Fin N → ZMod (M₀ * M₁)) := vecCRT ⁻¹' (T p₀ ×ˢ Trest)
    have hprod_eq : ∏ p ∈ insert p₀ P', M p = M₀ * M₁ := Finset.prod_insert hp₀
    let Tprod : Set (Fin N → ZMod (∏ p ∈ insert p₀ P', M p)) :=
      {y | (fun i ↦ ZMod.ringEquivCongr hprod_eq (y i)) ∈ Tprod₀}
    refine ⟨Tprod, ?_, ?_⟩
    · ext Q
      simp only [Finset.forall_mem_insert, Set.mem_ofPred]
      have hrest_Q : (∀ q ∈ P', (fun i ↦ (Q i : ZMod (M q))) ∈ T q) ↔
          (fun i ↦ (Q i : ZMod M₁)) ∈ Trest := by
        simpa only [Set.mem_ofPred] using Set.ext_iff.mp hset_rest Q
      rw [hrest_Q]
      simp only [Tprod, Tprod₀, Set.mem_ofPred, Set.mem_preimage, Set.mem_prod, vecCRT,
        Equiv.coe_fn_mk, ZMod.ringEquivCongr_intCast, map_intCast crt]
      rfl
    · have heq_card : Nat.card Tprod = Nat.card (T p₀) * Nat.card Trest := by
        let eCongr : (Fin N → ZMod (∏ p ∈ insert p₀ P', M p)) ≃ (Fin N → ZMod (M₀ * M₁)) :=
          Equiv.piCongrRight fun _ ↦ (ZMod.ringEquivCongr hprod_eq).toEquiv
        have h1 : Nat.card Tprod = Nat.card Tprod₀ :=
          Nat.card_congr (eCongr.subtypeEquiv fun _ ↦ Iff.rfl)
        have h2 : Nat.card Tprod₀ = Nat.card (T p₀ ×ˢ Trest : Set _) :=
          Nat.card_congr (vecCRT.subtypeEquiv fun _ ↦ Iff.rfl)
        rw [h1, h2, ← Nat.card_prod]
        exact Nat.card_congr (Equiv.Set.prod (T p₀) Trest)
      rw [heq_card, hprod_eq, Finset.prod_insert hp₀, ← hcard_rest]
      dsimp only [M₀, M₁]; push_cast; rw [mul_pow]; exact mul_div_mul_comm _ _ _ _

/-- Finite intersections of local affine liftings `⋂_{p ∈ P} S_p` over a finite set of primes `P`
have affine box density `∏_{p ∈ P} π(S_p)` (`v5_Submitted.tex:548-551, 606-607`). -/
theorem hasAffineBoxDensity_biInter_affineLiftingAt (d : ℕ) (P : Finset ℕ)
    (Sp : ℕ → Set (ProjCoeffSpace d))
    (hloc : ∀ p ∈ P, IsDefinedByLocalConditionAt d p (Sp p)) :
    HasAffineBoxDensity d (⋂ p ∈ P, affineLiftingAt d p (Sp p))
      (∏ p ∈ P, localAffineDensity d p (Sp p)) := by
  classical
  let N : ℕ := 2 * d + 2
  let M : ℕ → ℕ := fun p ↦ if hp : p ∈ P then p ^ (hloc p hp).choose_spec.choose else 1
  let T : ∀ p, Set (Fin N → ZMod (M p)) := fun p ↦
    if hp : p ∈ P then
      have heq : p ^ (hloc p hp).choose_spec.choose = M p := by simp [M, hp]
      {y | (fun i ↦ ZMod.ringEquivCongr heq.symm (y i)) ∈
        barAffineLifting (hloc p hp).choose_spec.choose_spec.2.choose}
    else Set.univ
  have hpos : ∀ p ∈ P, 1 ≤ M p := fun p hp ↦ by
    simp only [M, hp, ↓reduceDIte]; exact Nat.one_le_pow _ p (hloc p hp).prime.pos
  have hcop : (P : Set ℕ).Pairwise fun p q ↦ Nat.Coprime (M p) (M q) := by
    intro p hp q hq hpq; simp only [Finset.mem_coe] at hp hq; simp only [M, hp, hq, ↓reduceDIte]
    exact Nat.coprime_pow_primes _ _ (hloc p hp).prime (hloc q hq).prime hpq
  obtain ⟨Tprod, hset, hcard⟩ := exists_zmod_preimage_biInter_finset N P M T hpos hcop
  have hinter_eq : (⋂ p ∈ P, affineLiftingAt d p (Sp p)) =
      {Q : Fin N → ℤ | (fun i ↦ (Q i : ZMod (∏ p ∈ P, M p))) ∈ Tprod} := by
    rw [← hset]; ext Q; simp only [Set.mem_iInter]; refine forall₂_congr fun p hp ↦ ?_
    have hset_p := (congr_arg (affineLiftingAt d p)
      (hloc p hp).choose_spec.choose_spec.2.choose_spec).trans
      (affineLiftingAt_localConditionSet (hloc p hp).choose (hloc p hp).choose_spec.choose_spec.1
        (hloc p hp).choose_spec.choose_spec.2.choose)
    rw [hset_p]; simp only [T, hp, ↓reduceDIte, Set.mem_ofPred, ZMod.ringEquivCongr_intCast]; rfl
  have hprod_dens : (∏ p ∈ P, ((Nat.card (T p) : ℝ) / (M p : ℝ) ^ N)) =
      ∏ p ∈ P, localAffineDensity d p (Sp p) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    let n := (hloc p hp).choose_spec.choose
    let Sbar := (hloc p hp).choose_spec.choose_spec.2.choose
    have heq : p ^ n = M p := by simp [M, hp, n]
    let eCongr : (Fin N → ZMod (M p)) ≃ (Fin N → ZMod (p ^ n)) :=
      Equiv.piCongrRight fun _ ↦ (ZMod.ringEquivCongr heq.symm).toEquiv
    have hTp : T p = eCongr ⁻¹' barAffineLifting Sbar := by simp only [T, hp, ↓reduceDIte]; rfl
    have hcard_Tp : Nat.card (T p) = Nat.card (barAffineLifting Sbar) := by
      rw [hTp]; exact Nat.card_congr (eCongr.subtypeEquiv fun _ ↦ Iff.rfl)
    have hloc_dens := (congr_arg (localAffineDensity d p)
      (hloc p hp).choose_spec.choose_spec.2.choose_spec).trans
      (localAffineDensity_localConditionSet (hloc p hp).choose
        (hloc p hp).choose_spec.choose_spec.1 Sbar)
    rw [hloc_dens, hcard_Tp, ← heq]
  have hMprod_pos : 1 ≤ ∏ p ∈ P, M p := Nat.one_le_iff_ne_zero.mpr <|
    Finset.prod_ne_zero_iff.mpr fun q hq ↦ by have := hpos q hq; omega
  rw [hinter_eq, ← hprod_dens, ← hcard]
  exact hasAffineBoxDensity_zmod_preimage d hMprod_pos Tprod

end Papers.arxiv_2408_15648
