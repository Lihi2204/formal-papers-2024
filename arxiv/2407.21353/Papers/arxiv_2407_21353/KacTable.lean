module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takahilo Tanaka, Yu Nakayama, "Infinitely
   many new renormalization group flows between Virasoro minimal models from non-invertible
   symmetries", arXiv:2407.21353 (v1), https://arxiv.org/abs/2407.21353. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.ModularTensorExtension.AffineSl2Modularity
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Kac Table, Fundamental Domain, Conformal Weights, and Fusion Rules of $\mathcal{M}(p, q)$

Formalizes the Virasoro minimal model Kac table, Kac identification `(r, s) ~ (q - r, p - s)`,
central charge `c`, effective central charge `c_eff`, conformal weights `h_{r, s}`, the
fundamental domain `Γ`, its bijection with identified primary operators of cardinality
`(p - 1)(q - 1)/2`, and the primary fusion rules connected to `CategoryTheory.sl2Fusion`.

## Main declarations

- `Papers.arxiv_2407_21353.KacIdx`: Kac table coordinates `(r, s)` with `1 ≤ r < q`, `1 ≤ s < p`.
- `Papers.arxiv_2407_21353.Primary`: quotient of `KacIdx p q` by `(r, s) ~ (q - r, p - s)`.
- `Papers.arxiv_2407_21353.centralCharge`, `Papers.arxiv_2407_21353.effCentralCharge`.
- `Papers.arxiv_2407_21353.kacWeight`, `Papers.arxiv_2407_21353.Primary.weight`.
- `Papers.arxiv_2407_21353.FundDomain`, `Papers.arxiv_2407_21353.fundDomainEquivPrimary`,
  `Papers.arxiv_2407_21353.card_fundDomain`, `Papers.arxiv_2407_21353.card_primary`.
- `Papers.arxiv_2407_21353.su2Channel`, `Papers.arxiv_2407_21353.rawFusion`,
  `Papers.arxiv_2407_21353.su2Channel_eq_sl2Fusion`.

## Source correspondence

- `minimalmodelRGflow.tex`
  (`arXiv:2407.21353v1`):
  - Eq. (1): `centralCharge`, Eq. `\label{dimension}`: `kacWeight`, `Primary.weight`.
  - Eq. `\label{5}`: `rawFusion`, `su2Channel_eq_sl2Fusion`.
  - Eq. (4) & Fig. `\ref{zu1}`: `FundDomain`, `fundDomainEquivPrimary`, `card_fundDomain`,
    `fig1_fundDomain_card_9_4`.
  - `\label{claim}` (`c_eff`): `effCentralCharge`, `effCentralCharge_strictMono_left`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_21353

/-- Kac table coordinate `(r, s)` for the Virasoro minimal model `M(p, q)` with
`1 ≤ r < q` and `1 ≤ s < p`. -/
@[ext]
structure KacIdx (p q : ℕ) where
  /-- First Kac index `r` (`1 ≤ r < q`). -/
  r : ℕ
  /-- Second Kac index `s` (`1 ≤ s < p`). -/
  s : ℕ
  /-- Lower bound `1 ≤ r`. -/
  hr_pos : 1 ≤ r
  /-- Upper bound `r < q`. -/
  hr_lt : r < q
  /-- Lower bound `1 ≤ s`. -/
  hs_pos : 1 ≤ s
  /-- Upper bound `s < p`. -/
  hs_lt : s < p
  deriving DecidableEq

namespace KacIdx

/-- Equivalence between `KacIdx p q` and `Fin (q - 1) × Fin (p - 1)`. -/
@[expose]
def equivFinProd (p q : ℕ) : KacIdx p q ≃ Fin (q - 1) × Fin (p - 1) where
  toFun x := (⟨x.r - 1, by have := x.hr_pos; have := x.hr_lt; omega⟩,
    ⟨x.s - 1, by have := x.hs_pos; have := x.hs_lt; omega⟩)
  invFun y := ⟨y.1.1 + 1, y.2.1 + 1, by omega, by have := y.1.2; omega,
    by omega, by have := y.2.2; omega⟩
  left_inv x := by ext <;> have := x.hr_pos <;> have := x.hs_pos <;> simp <;> omega
  right_inv y := by ext <;> simp

@[simp]
theorem equivFinProd_symm_r (p q : ℕ) (x : Fin (q - 1)) (y : Fin (p - 1)) :
    ((equivFinProd p q).symm (x, y)).r = x.1 + 1 := rfl

@[simp]
theorem equivFinProd_symm_s (p q : ℕ) (x : Fin (q - 1)) (y : Fin (p - 1)) :
    ((equivFinProd p q).symm (x, y)).s = y.1 + 1 := rfl

instance (p q : ℕ) : Fintype (KacIdx p q) :=
  Fintype.ofEquiv (Fin (q - 1) × Fin (p - 1)) (equivFinProd p q).symm

@[simp]
theorem card (p q : ℕ) : Fintype.card (KacIdx p q) = (q - 1) * (p - 1) := by
  rw [Fintype.card_congr (equivFinProd p q), Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- The vacuum Kac index `(1, 1)` when `2 ≤ p` and `2 ≤ q`. -/
@[expose]
def vac {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) : KacIdx p q :=
  ⟨1, 1, le_rfl, by omega, le_rfl, by omega⟩

@[simp]
theorem vac_r {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) : (vac hp hq).r = 1 := rfl

@[simp]
theorem vac_s {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) : (vac hp hq).s = 1 := rfl

/-- The Kac identification reflection `(r, s) ↦ (q - r, p - s)`. -/
@[expose]
def flip {p q : ℕ} (x : KacIdx p q) : KacIdx p q where
  r := q - x.r
  s := p - x.s
  hr_pos := by have := x.hr_lt; omega
  hr_lt := by have := x.hr_pos; have := x.hr_lt; omega
  hs_pos := by have := x.hs_lt; omega
  hs_lt := by have := x.hs_pos; have := x.hs_lt; omega

@[simp]
theorem flip_r {p q : ℕ} (x : KacIdx p q) : x.flip.r = q - x.r := rfl

@[simp]
theorem flip_s {p q : ℕ} (x : KacIdx p q) : x.flip.s = p - x.s := rfl

@[simp]
theorem flip_flip {p q : ℕ} (x : KacIdx p q) : x.flip.flip = x := by
  ext <;> simp <;> [have := x.hr_lt; have := x.hs_lt] <;> omega

theorem flip_injective (p q : ℕ) : Function.Injective (@flip p q) := by
  intro a b h
  simpa using congrArg flip h

end KacIdx

/-- The Kac identification setoid `(r, s) ~ (q - r, p - s)` on `KacIdx p q`. -/
@[expose]
def kacSetoid (p q : ℕ) : Setoid (KacIdx p q) where
  r a b := a = b ∨ a = b.flip
  iseqv :=
    { refl a := Or.inl rfl
      symm := by
        rintro a b (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (by simp)
      trans := by
        rintro a b c (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (by simp) }

instance (p q : ℕ) : DecidableRel (kacSetoid p q).r :=
  fun a b ↦ inferInstanceAs (Decidable (a = b ∨ a = b.flip))

/-- The identified primary operators of `M(p, q)` as the quotient of `KacIdx p q` by
`(r, s) ~ (q - r, p - s)`. -/
abbrev Primary (p q : ℕ) : Type := Quotient (kacSetoid p q)

namespace Primary

/-- Construct an identified primary operator from a Kac index. -/
@[expose]
def mk {p q : ℕ} (x : KacIdx p q) : Primary p q := Quotient.mk (kacSetoid p q) x

theorem mk_def {p q : ℕ} (x : KacIdx p q) :
    mk x = Quotient.mk (kacSetoid p q) x := rfl

@[simp]
theorem mk_flip {p q : ℕ} (x : KacIdx p q) : mk x.flip = mk x :=
  Quotient.sound (Or.inr (by simp))

theorem mk_eq_iff {p q : ℕ} (a b : KacIdx p q) :
    mk a = mk b ↔ a = b ∨ a = b.flip :=
  Quotient.eq (r := kacSetoid p q)

/-- The vacuum primary operator `φ_{(1, 1)}` when `2 ≤ p` and `2 ≤ q`. -/
@[expose]
def vac {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) : Primary p q := mk (KacIdx.vac hp hq)

theorem vac_eq_mk {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    vac hp hq = mk (KacIdx.vac hp hq) := rfl

/-- The first-row primary operator `φ_{(r, 1)}` for `1 ≤ r < q`. -/
@[expose]
def firstRow {p q : ℕ} (hp : 2 ≤ p) (r : ℕ) (hr1 : 1 ≤ r) (hrq : r < q) : Primary p q :=
  mk ⟨r, 1, hr1, hrq, le_rfl, by omega⟩

theorem firstRow_def {p q : ℕ} (hp : 2 ≤ p) (r : ℕ) (hr1 : 1 ≤ r) (hrq : r < q) :
    firstRow hp r hr1 hrq = mk ⟨r, 1, hr1, hrq, le_rfl, by omega⟩ := rfl

/-- The first-column primary operator `φ_{(1, s)}` for `1 ≤ s < p`. -/
@[expose]
def firstCol {p q : ℕ} (hq : 2 ≤ q) (s : ℕ) (hs1 : 1 ≤ s) (hsp : s < p) : Primary p q :=
  mk ⟨1, s, le_rfl, by omega, hs1, hsp⟩

theorem firstCol_def {p q : ℕ} (hq : 2 ≤ q) (s : ℕ) (hs1 : 1 ≤ s) (hsp : s < p) :
    firstCol hq s hs1 hsp = mk ⟨1, s, le_rfl, by omega, hs1, hsp⟩ := rfl

end Primary

/-! ### Central Charge, Effective Central Charge, and Conformal Weights -/

/-- Central charge `c(p, q) = 1 - 6 (p - q)^2 / (p q)` of `M(p, q)`. -/
@[expose]
def centralCharge (p q : ℕ) : ℚ :=
  1 - 6 * ((p : ℚ) - q) ^ 2 / ((p : ℚ) * q)

lemma centralCharge_def (p q : ℕ) :
    centralCharge p q = 1 - 6 * ((p : ℚ) - q) ^ 2 / ((p : ℚ) * q) := rfl

theorem centralCharge_symm (p q : ℕ) : centralCharge p q = centralCharge q p := by
  simp only [centralCharge_def]
  ring

theorem centralCharge_ising : centralCharge 3 4 = 1 / 2 := by
  norm_num [centralCharge_def]

theorem centralCharge_tricriticalIsing : centralCharge 5 4 = 7 / 10 := by
  norm_num [centralCharge_def]

theorem centralCharge_leeYang : centralCharge 2 5 = -22 / 5 := by
  norm_num [centralCharge_def]

/-- Effective central charge `c_eff(p, q) = 1 - 6 / (p q)` of `M(p, q)`. -/
@[expose]
def effCentralCharge (p q : ℕ) : ℚ :=
  1 - 6 / ((p : ℚ) * q)

lemma effCentralCharge_def (p q : ℕ) :
    effCentralCharge p q = 1 - 6 / ((p : ℚ) * q) := rfl

/-- Effective central charge `c_eff(p, q)` is strictly increasing in `p > 0` for fixed
`q > 0`. -/
theorem effCentralCharge_strictMono_left {p₁ p₂ q : ℕ} (hp₁ : 0 < p₁) (hq : 0 < q)
    (hlt : p₁ < p₂) : effCentralCharge p₁ q < effCentralCharge p₂ q := by
  simp only [effCentralCharge_def]
  have h1 : (0 : ℚ) < (p₁ : ℚ) * q := by positivity
  have h2 : (p₁ : ℚ) * q < (p₂ : ℚ) * q := by
    have : (p₁ : ℚ) < p₂ := by exact_mod_cast hlt
    nlinarith [show (0 : ℚ) < q by exact_mod_cast hq]
  have hdiv : 6 / ((p₂ : ℚ) * q) < 6 / ((p₁ : ℚ) * q) :=
    div_lt_div_of_pos_left (by norm_num) h1 h2
  linarith

/-- Conformal weight `h_{r, s} = ((p r - q s)^2 - (p - q)^2) / (4 p q)`. -/
@[expose]
def kacWeight (p q r s : ℕ) : ℚ :=
  (((p : ℚ) * r - q * s) ^ 2 - ((p : ℚ) - q) ^ 2) / (4 * (p : ℚ) * q)

lemma kacWeight_def (p q r s : ℕ) :
    kacWeight p q r s = (((p : ℚ) * r - q * s) ^ 2 - ((p : ℚ) - q) ^ 2) / (4 * (p : ℚ) * q) := rfl

@[simp]
theorem kacWeight_one_one (p q : ℕ) : kacWeight p q 1 1 = 0 := by
  simp [kacWeight_def]

theorem kacWeight_flip {p q : ℕ} (x : KacIdx p q) :
    kacWeight p q x.flip.r x.flip.s = kacWeight p q x.r x.s := by
  simp only [kacWeight_def, KacIdx.flip_r, KacIdx.flip_s]
  have hr : x.r ≤ q := x.hr_lt.le
  have hs : x.s ≤ p := x.hs_lt.le
  rw [Nat.cast_sub hr, Nat.cast_sub hs]
  ring

/-- Conformal weight of an identified primary operator `Primary p q`. -/
def Primary.weight {p q : ℕ} : Primary p q → ℚ :=
  Quotient.lift (fun x : KacIdx p q ↦ kacWeight p q x.r x.s) (by
    intro a b hab
    rcases hab with rfl | rfl
    · rfl
    · exact kacWeight_flip b)

@[simp]
theorem Primary.weight_mk {p q : ℕ} (x : KacIdx p q) :
    (Primary.mk x).weight = kacWeight p q x.r x.s := by
  unfold Primary.weight Primary.mk
  rw [Quotient.lift_mk]

@[simp]
theorem Primary.weight_vac {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (Primary.vac hp hq).weight = 0 := by
  simp [Primary.vac]

theorem kacWeight_one_sub_one_sq (p q s : ℕ) (hp : 0 < p) (hq : 0 < q) :
    kacWeight p q 1 s =
      ((s : ℚ) - 1) * ((q : ℚ) * ((s : ℚ) + 1) - 2 * p) / (4 * p) := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [kacWeight_def]
  field_simp [hp0, hq0]
  ring

theorem kacWeight_step_r (p q r s : ℕ) (hp : 0 < p) (hq : 0 < q) :
    kacWeight p q (r + 1) s - kacWeight p q r s =
      ((p : ℚ) / q) * ((2 * (r : ℚ) + 1) / 4) - (s : ℚ) / 2 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [kacWeight_def]
  push_cast
  field_simp [hp0, hq0]
  ring

theorem kacWeight_step_two_r (p q r s : ℕ) (hp : 0 < p) (hq : 0 < q) :
    kacWeight p q (r + 2) s - kacWeight p q r s =
      ((p : ℚ) / q) * ((r : ℚ) + 1) - (s : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [kacWeight_def]
  push_cast
  field_simp [hp0, hq0]
  ring

/-! ### Fundamental Domain `Γ` and Cardinality `(p - 1)(q - 1)/2` -/

/-- Fundamental domain predicate `p r + q s < p q` on `KacIdx p q`. -/
@[expose]
def IsFundDomain (p q : ℕ) (x : KacIdx p q) : Prop :=
  p * x.r + q * x.s < p * q

instance (p q : ℕ) : DecidablePred (IsFundDomain p q) :=
  fun x ↦ inferInstanceAs (Decidable (p * x.r + q * x.s < p * q))

theorem isFundDomain_iff (p q : ℕ) (x : KacIdx p q) :
    IsFundDomain p q x ↔ p * x.r + q * x.s < p * q := Iff.rfl

/-- The fundamental domain `Γ = { (r, s) | 1 ≤ r < q, 1 ≤ s < p, p r + q s < p q }`. -/
abbrev FundDomain (p q : ℕ) : Type := { x : KacIdx p q // IsFundDomain p q x }

theorem kac_boundary_ne {p q : ℕ} (hpq : Nat.Coprime p q) (x : KacIdx p q) :
    p * x.r + q * x.s ≠ p * q := by
  intro h
  have hdvd : q ∣ p * x.r := by
    refine ⟨p - x.s, ?_⟩
    have hs : x.s ≤ p := x.hs_lt.le
    zify [hs] at h ⊢
    linarith
  have hqr : q ∣ x.r := hpq.symm.dvd_of_dvd_mul_left hdvd
  have hle : q ≤ x.r := Nat.le_of_dvd x.hr_pos hqr
  exact absurd hle (not_le_of_gt x.hr_lt)

theorem isFundDomain_flip_iff {p q : ℕ} (hpq : Nat.Coprime p q) (x : KacIdx p q) :
    IsFundDomain p q x.flip ↔ ¬ IsFundDomain p q x := by
  simp only [IsFundDomain, KacIdx.flip_r, KacIdx.flip_s]
  have hr : x.r ≤ q := x.hr_lt.le
  have hs : x.s ≤ p := x.hs_lt.le
  have hsum : p * (q - x.r) + q * (p - x.s) + (p * x.r + q * x.s) = 2 * (p * q) := by
    zify [hr, hs]
    ring
  have hne := kac_boundary_ne hpq x
  omega

/-- Canonical fundamental-domain representative in `FundDomain p q` of a `KacIdx p q`. -/
def KacIdx.toFundDomain {p q : ℕ} (hpq : Nat.Coprime p q) (x : KacIdx p q) : FundDomain p q :=
  if h : IsFundDomain p q x then ⟨x, h⟩
  else ⟨x.flip, (isFundDomain_flip_iff hpq x).mpr h⟩

lemma KacIdx.toFundDomain_flip {p q : ℕ} (hpq : Nat.Coprime p q) (x : KacIdx p q) :
    x.flip.toFundDomain hpq = x.toFundDomain hpq := by
  simp only [KacIdx.toFundDomain]
  have hflip := isFundDomain_flip_iff hpq x
  split_ifs with h1 h2 h3
  · exact absurd h2 (hflip.mp h1)
  · simp
  · simp
  · exact absurd (hflip.mpr h3) h1

lemma KacIdx.toFundDomain_mk_eq {p q : ℕ} (hpq : Nat.Coprime p q) (x : KacIdx p q) :
    Primary.mk (x.toFundDomain hpq).1 = Primary.mk x := by
  simp only [KacIdx.toFundDomain]
  split_ifs <;> simp

/-- Bijection `Γ ≃ Primary p q` between the fundamental domain and identified primaries. -/
def fundDomainEquivPrimary {p q : ℕ} (hpq : Nat.Coprime p q) :
    FundDomain p q ≃ Primary p q where
  toFun x := Primary.mk x.1
  invFun := Quotient.lift (KacIdx.toFundDomain hpq) (by
    intro a b hab
    rcases hab with rfl | rfl
    · rfl
    · exact KacIdx.toFundDomain_flip hpq b)
  left_inv x := by
    apply Subtype.ext
    dsimp
    rw [Primary.mk, Quotient.lift_mk, KacIdx.toFundDomain]
    split_ifs with h
    · rfl
    · exact absurd x.2 h
  right_inv u := by
    induction u using Quotient.inductionOn with
    | h x => exact KacIdx.toFundDomain_mk_eq hpq x

@[simp]
theorem fundDomainEquivPrimary_apply {p q : ℕ} (hpq : Nat.Coprime p q) (x : FundDomain p q) :
    fundDomainEquivPrimary hpq x = Primary.mk x.1 := by
  unfold fundDomainEquivPrimary; rfl

/-- The fundamental domain `Γ` has cardinality `(p - 1) * (q - 1) / 2` for coprime `(p, q)`. -/
theorem card_fundDomain {p q : ℕ} (hpq : Nat.Coprime p q) :
    Fintype.card (FundDomain p q) = (p - 1) * (q - 1) / 2 := by
  classical
  have hdisj : Disjoint
      (Finset.univ.filter (IsFundDomain p q))
      (Finset.univ.filter (fun x : KacIdx p q ↦ ¬ IsFundDomain p q x)) :=
    Finset.disjoint_filter.mpr fun _ _ h h' ↦ h' h
  have hunion :
      Finset.univ.filter (IsFundDomain p q) ∪
        Finset.univ.filter (fun x : KacIdx p q ↦ ¬ IsFundDomain p q x) = Finset.univ := by
    ext x
    simp [em]
  have heq :
      (Finset.univ.filter (IsFundDomain p q)).card =
        (Finset.univ.filter (fun x : KacIdx p q ↦ ¬ IsFundDomain p q x)).card := by
    refine Finset.card_bij (fun x _ ↦ x.flip) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact fun h ↦ (isFundDomain_flip_iff hpq x).mp h hx
    · intro a _ b _ h
      exact KacIdx.flip_injective p q h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨y.flip, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (isFundDomain_flip_iff hpq y).mpr hy
  have htotal : (Finset.univ.filter (IsFundDomain p q)).card * 2 = (p - 1) * (q - 1) := by
    have hsum := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, ← heq, Finset.card_univ, KacIdx.card] at hsum
    linarith [mul_comm (q - 1) (p - 1)]
  rw [Fintype.card_subtype, ← htotal, Nat.mul_div_cancel _ (by decide)]

/-- `Primary p q` has cardinality `(p - 1) * (q - 1) / 2` for coprime `(p, q)`. -/
theorem card_primary {p q : ℕ} (hpq : Nat.Coprime p q) :
    Fintype.card (Primary p q) = (p - 1) * (q - 1) / 2 := by
  rw [← Fintype.card_congr (fundDomainEquivPrimary hpq), card_fundDomain hpq]

/-- Figure 1: for `M(9, 4)`, the fundamental domain `Γ` has `12` Kac indices. -/
theorem fig1_fundDomain_card_9_4 : Fintype.card (FundDomain 9 4) = 12 := by
  rw [card_fundDomain (by decide)]

/-! ### Fusion Rules and Bridge to `CategoryTheory.sl2Fusion` -/

/-- Single-factor truncated `SU(2)_{q - 2}` fusion multiplicity `N_{r, m}^k` on Kac indices
`1 ≤ r, m, k < q` from Eq. `\label{5}`. -/
@[expose]
def su2Channel (q r m k : ℕ) : ℕ :=
  if 1 + Int.natAbs ((r : ℤ) - m) ≤ k ∧
      k ≤ min (r + m - 1) (2 * q - 1 - r - m) ∧
      (k + r + m) % 2 = 1 then 1 else 0

lemma su2Channel_def (q r m k : ℕ) :
    su2Channel q r m k =
      if 1 + Int.natAbs ((r : ℤ) - m) ≤ k ∧
          k ≤ min (r + m - 1) (2 * q - 1 - r - m) ∧
          (k + r + m) % 2 = 1 then 1 else 0 := rfl

theorem su2Channel_eq_one_iff (q r m k : ℕ) :
    su2Channel q r m k = 1 ↔
      1 + Int.natAbs ((r : ℤ) - m) ≤ k ∧
        k ≤ min (r + m - 1) (2 * q - 1 - r - m) ∧
        (k + r + m) % 2 = 1 := by
  simp only [su2Channel_def, ite_eq_left_iff, Nat.zero_ne_one, imp_false, not_not]

theorem su2Channel_le_one (q r m k : ℕ) : su2Channel q r m k ≤ 1 := by
  unfold su2Channel
  split_ifs <;> omega

theorem su2Channel_comm (q r m k : ℕ) : su2Channel q r m k = su2Channel q m r k := by
  simp only [su2Channel_def]
  congr 1
  apply propext
  have habs : Int.natAbs ((r : ℤ) - m) = Int.natAbs ((m : ℤ) - r) := by
    rw [← Int.natAbs_neg, neg_sub]
  rw [habs]
  have h1 : r + m - 1 = m + r - 1 := by omega
  have h2 : 2 * q - 1 - r - m = 2 * q - 1 - m - r := by omega
  have h3 : (k + r + m) % 2 = (k + m + r) % 2 := by ring_nf
  rw [h1, h2, h3]

/-- Identification of `su2Channel q` with `CategoryTheory.sl2Fusion (q - 2)` on
`1 ≤ r, m, k < q`. -/
theorem su2Channel_eq_sl2Fusion {q : ℕ} (hq : 2 ≤ q) (r m k : ℕ)
    (hr1 : 1 ≤ r) (hrq : r < q) (hm1 : 1 ≤ m) (hmq : m < q) (hk1 : 1 ≤ k) (hkq : k < q) :
    su2Channel q r m k =
      CategoryTheory.sl2Fusion (q - 2)
        ⟨r - 1, by omega⟩ ⟨m - 1, by omega⟩ ⟨k - 1, by omega⟩ := by
  have hdef :
      CategoryTheory.sl2Fusion (q - 2)
          ⟨r - 1, by omega⟩ ⟨m - 1, by omega⟩ ⟨k - 1, by omega⟩ =
        if (r - 1) + (m - 1) + (k - 1) ≤ 2 * (q - 2) ∧
            Even ((r - 1) + (m - 1) + (k - 1)) ∧
            r - 1 ≤ (m - 1) + (k - 1) ∧ m - 1 ≤ (r - 1) + (k - 1) ∧
            k - 1 ≤ (r - 1) + (m - 1) then 1 else 0 := rfl
  rw [su2Channel_def, hdef]
  congr 1
  apply propext
  simp only [Nat.even_iff]
  omega

theorem su2Channel_one_left {q : ℕ} (m k : ℕ) (hm1 : 1 ≤ m) (hmq : m < q) :
    su2Channel q 1 m k = if m = k then 1 else 0 := by
  unfold su2Channel
  congr 1
  apply propext
  omega

theorem su2Channel_one_right {q : ℕ} (r k : ℕ) (hr1 : 1 ≤ r) (hrq : r < q) :
    su2Channel q r 1 k = if r = k then 1 else 0 := by
  rw [su2Channel_comm, su2Channel_one_left r k hr1 hrq]

theorem su2Channel_flip_left_right {q : ℕ} (r m k : ℕ)
    (hr1 : 1 ≤ r) (hrq : r < q) (hm1 : 1 ≤ m) (hmq : m < q) (hk1 : 1 ≤ k) (hkq : k < q) :
    su2Channel q (q - r) m (q - k) = su2Channel q r m k := by
  unfold su2Channel
  congr 1
  apply propext
  omega

theorem su2Channel_flip_both {q : ℕ} (r m k : ℕ)
    (hr1 : 1 ≤ r) (hrq : r < q) (_hm1 : 1 ≤ m) (hmq : m < q) (hk1 : 1 ≤ k) (hkq : k < q) :
    su2Channel q (q - r) (q - m) k = su2Channel q r m k := by
  unfold su2Channel
  congr 1
  apply propext
  omega

theorem su2Channel_symm_out {q : ℕ} (r m k : ℕ)
    (hr1 : 1 ≤ r) (hrq : r < q) (hm1 : 1 ≤ m) (hmq : m < q) (hk1 : 1 ≤ k) (hkq : k < q) :
    su2Channel q r m k = su2Channel q r k m := by
  unfold su2Channel
  congr 1
  apply propext
  omega

theorem su2Channel_q_sub_one {q : ℕ} (hq : 2 ≤ q) (m k : ℕ)
    (hm1 : 1 ≤ m) (hmq : m < q) (hk1 : 1 ≤ k) (hkq : k < q) :
    su2Channel q (q - 1) m k = if k = q - m then 1 else 0 := by
  unfold su2Channel
  congr 1
  apply propext
  omega

/-- Un-identified primary fusion multiplicity on `KacIdx p q` from Eq. `\label{5}`. -/
@[expose]
def rawFusion (p q : ℕ) (a b c : KacIdx p q) : ℕ :=
  su2Channel q a.r b.r c.r * su2Channel p a.s b.s c.s

lemma rawFusion_def (p q : ℕ) (a b c : KacIdx p q) :
    rawFusion p q a b c = su2Channel q a.r b.r c.r * su2Channel p a.s b.s c.s := rfl

theorem rawFusion_le_one (p q : ℕ) (a b c : KacIdx p q) : rawFusion p q a b c ≤ 1 := by
  rw [rawFusion_def]
  exact Nat.mul_le_mul (su2Channel_le_one q a.r b.r c.r) (su2Channel_le_one p a.s b.s c.s)

theorem rawFusion_comm (p q : ℕ) (a b c : KacIdx p q) :
    rawFusion p q a b c = rawFusion p q b a c := by
  simp only [rawFusion_def, su2Channel_comm]

theorem rawFusion_flip_flip {p q : ℕ} (a b c : KacIdx p q) :
    rawFusion p q a.flip b.flip c = rawFusion p q a b c := by
  simp only [rawFusion_def, KacIdx.flip_r, KacIdx.flip_s]
  rw [su2Channel_flip_both a.r b.r c.r a.hr_pos a.hr_lt b.hr_pos b.hr_lt c.hr_pos c.hr_lt,
    su2Channel_flip_both a.s b.s c.s a.hs_pos a.hs_lt b.hs_pos b.hs_lt c.hs_pos c.hs_lt]

theorem rawFusion_flip_left_out {p q : ℕ} (a b c : KacIdx p q) :
    rawFusion p q a.flip b c.flip = rawFusion p q a b c := by
  simp only [rawFusion_def, KacIdx.flip_r, KacIdx.flip_s]
  rw [su2Channel_flip_left_right a.r b.r c.r a.hr_pos a.hr_lt b.hr_pos b.hr_lt c.hr_pos c.hr_lt,
    su2Channel_flip_left_right a.s b.s c.s a.hs_pos a.hs_lt b.hs_pos b.hs_lt c.hs_pos c.hs_lt]

theorem rawFusion_flip_right_out {p q : ℕ} (a b c : KacIdx p q) :
    rawFusion p q a b.flip c.flip = rawFusion p q a b c := by
  rw [rawFusion_comm, rawFusion_flip_left_out, rawFusion_comm]

theorem rawFusion_vac_left {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (b c : KacIdx p q) :
    rawFusion p q (KacIdx.vac hp hq) b c = if b = c then 1 else 0 := by
  simp only [rawFusion_def, KacIdx.vac_r, KacIdx.vac_s]
  rw [su2Channel_one_left b.r c.r b.hr_pos b.hr_lt,
    su2Channel_one_left b.s c.s b.hs_pos b.hs_lt]
  by_cases h : b = c
  · subst h; simp
  · have hne : b.r ≠ c.r ∨ b.s ≠ c.s := by
      by_contra hcon
      push Not at hcon
      exact h (KacIdx.ext hcon.1 hcon.2)
    rcases hne with hne_r | hne_s
    · simp [h, hne_r]
    · simp [h, hne_s]

end Papers.arxiv_2407_21353
