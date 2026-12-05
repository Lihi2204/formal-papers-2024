module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krumnow, Zoltán Zimborás, Jens
   Eisert, "Extendibility of fermionic states and rigorous ground state approximations of
   interacting fermionic systems", arXiv:2410.08322 (v1), https://arxiv.org/abs/2410.08322.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Order.Prod.Lex.Basic

/-!
# Fermionic Fock Space, Jordan–Wigner Majorana Operators, Parity Channel, and Site Swaps

Formalizes the fermionic operator algebra from Section 2 of Krumnow–Zimborás–Eisert,
`arXiv:2410.08322v1`:
- Jordan–Wigner Majorana operators `majoranaOp`, CAR, and creation/annihilation/number operators;
- Local/total parity `localParity`/`totalParity`, ordered monomials `siteMonomial`/
  `majoranaMonomial`, orthogonality, full basis expansion, and Parseval identities;
- Physical fermionic states `IsFermionicState`, parity-dephasing channel `parityChannel`,
  totally even/odd operators, and product-state preservation;
- Fermionic mode-swap and site-swap unitaries `fermionicModeSwap`/`fermionicSiteSwap`.
All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_08322

/-! ### Section 1: Fermionic Fock Space and Jordan–Wigner Majorana Operators -/

/-- Local Fock configuration for `p` fermionic modes at a single site. -/
abbrev SiteConfig (p : ℕ) : Type := Fin p → Bool
/-- Global Fock configuration for `p` fermionic modes per site on vertex set `V`. -/
abbrev FockConfig (V : Type*) (p : ℕ) : Type _ := V → SiteConfig p
/-- Local site parity eigenvalue `∏ α, (-1)^{s α}` for a single-site configuration `s`. -/
def siteParitySign {p : ℕ} (s : SiteConfig p) : ℂ := ∏ α : Fin p, if s α then (-1 : ℂ) else 1

theorem siteParitySign_eq {p : ℕ} (s : SiteConfig p) :
    siteParitySign s = ∏ α : Fin p, if s α then (-1 : ℂ) else 1 := by rfl

@[simp] theorem siteParitySign_mul_self {p : ℕ} (s : SiteConfig p) :
    siteParitySign s * siteParitySign s = 1 := by
  simp only [siteParitySign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun α _ ↦ by cases s α <;> simp
theorem siteParitySign_eq_one_or_neg_one {p : ℕ} (s : SiteConfig p) :
    siteParitySign s = 1 ∨ siteParitySign s = -1 :=
  sq_eq_one_iff.mp (by rw [sq]; exact siteParitySign_mul_self s)
@[simp] theorem star_siteParitySign {p : ℕ} (s : SiteConfig p) :
    star (siteParitySign s) = siteParitySign s := by
  simp only [siteParitySign, star_prod]
  exact Finset.prod_congr rfl fun α _ ↦ by cases s α <;> simp
theorem card_fockConfig (V : Type*) [Fintype V] [DecidableEq V] (p : ℕ) :
    Fintype.card (FockConfig V p) = 2 ^ (p * Fintype.card V) := by
  simp [FockConfig, SiteConfig, pow_mul]

section FlipMode
variable {V : Type*} [DecidableEq V] {p : ℕ}
/-- Flip the occupation bit at site `j` and local mode `α`. -/
def flipMode (j : V) (α : Fin p) (x : FockConfig V p) : FockConfig V p :=
  Function.update x j (Function.update (x j) α !(x j α))
theorem flipMode_apply_site_self (j : V) (α : Fin p) (x : FockConfig V p) :
    flipMode j α x j = Function.update (x j) α !(x j α) := by simp [flipMode]
@[simp] theorem flipMode_apply_self (j : V) (α : Fin p) (x : FockConfig V p) :
    flipMode j α x j α = !(x j α) := by simp [flipMode]
theorem flipMode_apply_of_ne {j k : V} {α β : Fin p} (h : k ≠ j ∨ β ≠ α) (x : FockConfig V p) :
    flipMode j α x k β = x k β := by
  by_cases hkj : k = j
  · subst hkj; simp [flipMode, h.resolve_left (not_not.mpr rfl)]
  · simp [flipMode, hkj]
@[simp] theorem flipMode_flipMode (j : V) (α : Fin p) (x : FockConfig V p) :
    flipMode j α (flipMode j α x) = x := by
  ext k β; by_cases h : k = j ∧ β = α
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp [flipMode_apply_of_ne (not_and_or.mp h)]
theorem flipMode_comm (j k : V) (α β : Fin p) (x : FockConfig V p) :
    flipMode j α (flipMode k β x) = flipMode k β (flipMode j α x) := by
  ext l γ; by_cases h1 : l = j ∧ γ = α <;> by_cases h2 : l = k ∧ γ = β
  · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rfl
  · rcases h1 with ⟨rfl, rfl⟩; simp [flipMode_apply_of_ne (not_and_or.mp h2)]
  · rcases h2 with ⟨rfl, rfl⟩; simp [flipMode_apply_of_ne (not_and_or.mp h1)]
  · simp [flipMode_apply_of_ne (not_and_or.mp h1), flipMode_apply_of_ne (not_and_or.mp h2)]
theorem flipMode_eq_iff (j : V) (α : Fin p) (x y : FockConfig V p) :
    flipMode j α x = y ↔ x = flipMode j α y :=
  ⟨fun h ↦ by rw [← h, flipMode_flipMode], fun h ↦ by rw [h, flipMode_flipMode]⟩
theorem siteParitySign_flipMode (j k : V) (α : Fin p) (x : FockConfig V p) :
    siteParitySign (flipMode j α x k) =
      if k = j then -siteParitySign (x k) else siteParitySign (x k) := by
  by_cases hk : k = j
  · subst hk; simp only [ite_true, siteParitySign]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ α),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ α), flipMode_apply_self, Finset.prod_congr rfl
        fun β hβ ↦ by rw [flipMode_apply_of_ne (Or.inr (Finset.ne_of_mem_erase hβ))]]
    cases x k α <;> simp
  · simp only [hk, ite_false, siteParitySign]
    exact Finset.prod_congr rfl fun β _ ↦ by rw [flipMode_apply_of_ne (Or.inl hk)]
end FlipMode

section MajoranaAlgebra
variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
/-- Jordan–Wigner parity sign `(-1)^(occupied modes lexicographically before (j, α))`. -/
def jwSign (j : V) (α : Fin p) (x : FockConfig V p) : ℂ :=
  ∏ k : V, ∏ β : Fin p, if (k < j ∨ (k = j ∧ β < α)) ∧ x k β = true then (-1 : ℂ) else 1
theorem jwSign_eq (j : V) (α : Fin p) (x : FockConfig V p) :
    jwSign j α x =
      ∏ k : V, ∏ β : Fin p,
        if (k < j ∨ (k = j ∧ β < α)) ∧ x k β = true then (-1 : ℂ) else 1 := by rfl
@[simp] theorem jwSign_mul_self (j : V) (α : Fin p) (x : FockConfig V p) :
    jwSign j α x * jwSign j α x = 1 := by
  simp only [jwSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun _ _ ↦ Finset.prod_eq_one fun _ _ ↦ by split_ifs <;> norm_num
@[simp] theorem star_jwSign (j : V) (α : Fin p) (x : FockConfig V p) :
    star (jwSign j α x) = jwSign j α x := by
  simp only [jwSign, star_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> simp
theorem jwSign_flipMode (j k : V) (α β : Fin p) (x : FockConfig V p) :
    jwSign j α (flipMode k β x) =
      if k < j ∨ (k = j ∧ β < α) then -jwSign j α x else jwSign j α x := by
  classical
  simp only [jwSign]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    Finset.prod_congr rfl fun k' hk' ↦ Finset.prod_congr rfl fun _ _ ↦ by
      rw [flipMode_apply_of_ne (Or.inl (Finset.ne_of_mem_erase hk'))],
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ β),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ β), flipMode_apply_self, Finset.prod_congr rfl
      fun β' hβ' ↦ by rw [flipMode_apply_of_ne (Or.inr (Finset.ne_of_mem_erase hβ'))]]
  by_cases hlt : k < j ∨ k = j ∧ β < α
  · simp only [hlt, true_and, ite_true]; cases x k β <;> simp
  · simp only [hlt, false_and, ite_false]

/-- Local mode index `α ∈ Fin p` associated with Majorana index `γ ∈ Fin (2 * p)`. -/
def majoranaMode (γ : Fin (2 * p)) : Fin p := ⟨γ.val / 2, by omega⟩
/-- Local Pauli phase factor (`1` for `X`, `±i` for `Y`). -/
def majoranaPhase (oddBit occ : Bool) : ℂ :=
  if oddBit then (if occ then Complex.I else -Complex.I) else 1
/-- Jordan–Wigner Majorana operator `m_j^γ` on `FockConfig V p`. -/
def majoranaOp (j : V) (γ : Fin (2 * p)) : Matrix (FockConfig V p) (FockConfig V p) ℂ :=
  Matrix.of fun x y ↦ if y = flipMode j (majoranaMode γ) x then
    jwSign j (majoranaMode γ) x * majoranaPhase (decide (γ.val % 2 = 1)) (x j (majoranaMode γ))
    else 0
theorem majoranaOp_apply (j : V) (γ : Fin (2 * p)) (x y : FockConfig V p) :
    majoranaOp j γ x y = if y = flipMode j (majoranaMode γ) x then
      jwSign j (majoranaMode γ) x *
        majoranaPhase (decide (γ.val % 2 = 1)) (x j (majoranaMode γ)) else 0 := by simp [majoranaOp]
theorem majoranaOp_isHermitian (j : V) (γ : Fin (2 * p)) : (majoranaOp j γ).IsHermitian := by
  ext x y; simp only [Matrix.conjTranspose_apply, majoranaOp_apply]
  by_cases h : y = flipMode j (majoranaMode γ) x
  · subst h
    have hjw : jwSign j (majoranaMode γ) (flipMode j (majoranaMode γ) x) =
        jwSign j (majoranaMode γ) x := by rw [jwSign_flipMode]; simp
    simp only [flipMode_flipMode, ite_true, star_mul', star_jwSign, hjw, flipMode_apply_self]
    congr 1; simp only [majoranaPhase]
    cases decide (γ.val % 2 = 1) <;> cases x j (majoranaMode γ) <;> simp
  · simp only [h, show x ≠ flipMode j (majoranaMode γ) y from
      fun hx ↦ h ((flipMode_eq_iff _ _ _ _).mpr hx).symm, ite_false, star_zero]
theorem majoranaOp_mul_apply (j k : V) (γ δ : Fin (2 * p)) (x y : FockConfig V p) :
    (majoranaOp j γ * majoranaOp k δ) x y =
      if y = flipMode k (majoranaMode δ) (flipMode j (majoranaMode γ) x) then
        jwSign j (majoranaMode γ) x *
          majoranaPhase (decide (γ.val % 2 = 1)) (x j (majoranaMode γ)) *
          (jwSign k (majoranaMode δ) (flipMode j (majoranaMode γ) x) *
            majoranaPhase (decide (δ.val % 2 = 1))
              (flipMode j (majoranaMode γ) x k (majoranaMode δ))) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (flipMode j (majoranaMode γ) x)]
  · simp only [majoranaOp_apply, ite_true]; split_ifs <;> simp
  · intro z _ hz; simp [majoranaOp_apply, hz]
  · intro h; exact absurd (Finset.mem_univ _) h
theorem majoranaOp_mul_self (j : V) (γ : Fin (2 * p)) : majoranaOp j γ * majoranaOp j γ = 1 := by
  ext x y; rw [majoranaOp_mul_apply, flipMode_flipMode, Matrix.one_apply]
  by_cases h : x = y
  · subst h; set α := majoranaMode γ; set b := decide (γ.val % 2 = 1)
    have hjw : jwSign j α (flipMode j α x) = jwSign j α x := by rw [jwSign_flipMode]; simp
    have hp : majoranaPhase b (x j α) * majoranaPhase b (!(x j α)) = 1 := by
      simp only [majoranaPhase]; cases b <;> cases x j α <;> simp
    simp only [ite_true, hjw, flipMode_apply_self]
    linear_combination (jwSign_mul_self j α x) *
      (majoranaPhase b (x j α) * majoranaPhase b (!(x j α))) + hp
  · simp [h, Ne.symm h]
theorem majoranaOp_anticommute {j k : V} {γ δ : Fin (2 * p)} (hne : (j, γ) ≠ (k, δ)) :
    majoranaOp j γ * majoranaOp k δ + majoranaOp k δ * majoranaOp j γ = 0 := by
  ext x y; simp only [Matrix.add_apply, Matrix.zero_apply, majoranaOp_mul_apply,
    flipMode_comm j k (majoranaMode γ) (majoranaMode δ)]
  split_ifs with hy
  · set α := majoranaMode γ; set β := majoranaMode δ
    set p₁ := decide (γ.val % 2 = 1); set p₂ := decide (δ.val % 2 = 1)
    by_cases hmode : j = k ∧ α = β
    · rcases hmode with ⟨rfl, hm⟩
      have hdiv : γ.val / 2 = δ.val / 2 := congrArg Fin.val hm
      have hne' : γ.val ≠ δ.val := fun h ↦ hne (Prod.ext rfl (Fin.ext h))
      have hpar : p₁ ≠ p₂ := fun h ↦ by
        have := congrArg (· = true) h; simp [p₁, p₂] at this; omega
      rw [hm, jwSign_flipMode]
      simp only [lt_self_iff_false, and_false, or_self, ite_false, flipMode_apply_self]
      have hph : majoranaPhase p₁ (x j β) * majoranaPhase p₂ (!(x j β)) +
          majoranaPhase p₂ (x j β) * majoranaPhase p₁ (!(x j β)) = 0 := by
        simp only [majoranaPhase]; cases h1 : p₁ <;> cases h2 : p₂
        · exact absurd (h1.trans h2.symm) hpar
        · cases x j β <;> simp
        · cases x j β <;> simp
        · exact absurd (h1.trans h2.symm) hpar
      linear_combination (jwSign j β x * jwSign j β x) * hph
    · have hne1 : j ≠ k ∨ α ≠ β := not_and_or.mp hmode
      rw [flipMode_apply_of_ne (hne1.elim (Or.inl ∘ Ne.symm) (Or.inr ∘ Ne.symm)),
        flipMode_apply_of_ne hne1, jwSign_flipMode, jwSign_flipMode]
      rcases lt_trichotomy (toLex (j, α)) (toLex (k, β)) with hlt | heq | hgt
      · have h1 : j < k ∨ j = k ∧ α < β := by simpa [Prod.Lex.lt_iff] using hlt
        have h2 : ¬(k < j ∨ k = j ∧ β < α) := by simpa [Prod.Lex.lt_iff] using not_lt.mpr hlt.le
        simp only [h1, h2, ite_true, ite_false]; ring
      · exact absurd (Prod.mk.inj (toLex.injective heq)) hmode
      · have h1 : k < j ∨ k = j ∧ β < α := by simpa [Prod.Lex.lt_iff] using hgt
        have h2 : ¬(j < k ∨ j = k ∧ α < β) := by simpa [Prod.Lex.lt_iff] using not_lt.mpr hgt.le
        simp only [h1, h2, ite_true, ite_false]; ring
  · simp
/-- Canonical anticommutation relations (CAR) for Jordan–Wigner Majorana operators. -/
theorem majoranaOp_car (j k : V) (γ δ : Fin (2 * p)) :
    majoranaOp j γ * majoranaOp k δ + majoranaOp k δ * majoranaOp j γ =
      if j = k ∧ γ = δ then (2 : ℂ) • 1 else 0 := by
  by_cases h : j = k ∧ γ = δ
  · rcases h with ⟨rfl, rfl⟩; simp [majoranaOp_mul_self, two_smul]
  · simp only [h, ite_false]; exact majoranaOp_anticommute fun heq ↦ h (Prod.mk.inj heq)
theorem majoranaOp_mem_unitaryGroup (j : V) (γ : Fin (2 * p)) :
    majoranaOp j γ ∈ Matrix.unitaryGroup (FockConfig V p) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (majoranaOp_isHermitian j γ).eq, majoranaOp_mul_self]
theorem l2_opNorm_of_unitary {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) : ‖U‖ = 1 := by
  have h1 : ‖U‖ ^ 2 = ‖(1 : Matrix n n ℂ)‖ := by
    have hc := CStarRing.norm_star_mul_self (x := U)
    rw [Matrix.star_eq_conjTranspose, hU] at hc; linarith [sq ‖U‖]
  have hone : ‖(1 : Matrix n n ℂ)‖ = 1 := le_antisymm Matrix.l2_opNorm_one_le (by
    obtain ⟨x₀⟩ := ‹Nonempty n›
    simpa only [Matrix.one_apply_eq, norm_one] using
      Matrix.norm_apply_le_l2_opNorm (1 : Matrix n n ℂ) x₀ x₀)
  nlinarith [norm_nonneg U, h1, hone]
theorem l2_opNorm_majoranaOp (j : V) (γ : Fin (2 * p)) : ‖majoranaOp j γ‖ = 1 :=
  l2_opNorm_of_unitary (by rw [(majoranaOp_isHermitian j γ).eq, majoranaOp_mul_self])

/-- Even Majorana index `2α` in `Fin (2 * p)`. -/
def evenMajoranaIdx (α : Fin p) : Fin (2 * p) := ⟨2 * α.val, by omega⟩
/-- Odd Majorana index `2α + 1` in `Fin (2 * p)`. -/
def oddMajoranaIdx (α : Fin p) : Fin (2 * p) := ⟨2 * α.val + 1, by omega⟩
/-- Fermionic annihilation operator `f_j^α = (m_j^{2α} + i m_j^{2α+1}) / 2`. -/
def fermionAnnihilate (j : V) (α : Fin p) : Matrix (FockConfig V p) (FockConfig V p) ℂ :=
  (1 / 2 : ℂ) • (majoranaOp j (evenMajoranaIdx α) + Complex.I • majoranaOp j (oddMajoranaIdx α))
/-- Fermionic creation operator `(f_j^α)† = (m_j^{2α} - i m_j^{2α+1}) / 2`. -/
def fermionCreate (j : V) (α : Fin p) : Matrix (FockConfig V p) (FockConfig V p) ℂ :=
  (fermionAnnihilate j α)ᴴ
/-- Fermionic mode number operator `n_j^α = (f_j^α)† f_j^α`. -/
def fermionNumber (j : V) (α : Fin p) : Matrix (FockConfig V p) (FockConfig V p) ℂ :=
  fermionCreate j α * fermionAnnihilate j α
theorem fermionCreate_eq (j : V) (α : Fin p) :
    fermionCreate j α = (1 / 2 : ℂ) • (majoranaOp j (evenMajoranaIdx α) -
      Complex.I • majoranaOp j (oddMajoranaIdx α)) := by
  simp only [fermionCreate, fermionAnnihilate, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    (majoranaOp_isHermitian _ _).eq, star_div₀, star_one, star_ofNat, Complex.star_def,
    Complex.conj_I, neg_smul, sub_eq_add_neg]
theorem majoranaOp_even_eq_create_add_annihilate (j : V) (α : Fin p) :
    majoranaOp j (evenMajoranaIdx α) = fermionCreate j α + fermionAnnihilate j α := by
  rw [fermionCreate_eq, fermionAnnihilate]; ext x y; simp; ring
theorem majoranaOp_odd_eq_I_mul_create_sub_annihilate (j : V) (α : Fin p) :
    majoranaOp j (oddMajoranaIdx α) = Complex.I • (fermionCreate j α - fermionAnnihilate j α) := by
  rw [fermionCreate_eq, fermionAnnihilate]; ext x y; simp; ring_nf; simp [Complex.I_sq]
private lemma majorana_comb_car (c₁ c₂ : ℂ) (j k : V) (α β : Fin p) :
    ((1 / 2 : ℂ) • (majoranaOp j (evenMajoranaIdx α) + c₁ • majoranaOp j (oddMajoranaIdx α))) *
      ((1 / 2 : ℂ) • (majoranaOp k (evenMajoranaIdx β) + c₂ • majoranaOp k (oddMajoranaIdx β))) +
    ((1 / 2 : ℂ) • (majoranaOp k (evenMajoranaIdx β) + c₂ • majoranaOp k (oddMajoranaIdx β))) *
      ((1 / 2 : ℂ) • (majoranaOp j (evenMajoranaIdx α) + c₁ • majoranaOp j (oddMajoranaIdx α))) =
    if j = k ∧ α = β then ((1 + c₁ * c₂) / 2 : ℂ) • 1 else 0 := by
  set e₁ := majoranaOp j (evenMajoranaIdx α); set o₁ := majoranaOp j (oddMajoranaIdx α)
  set e₂ := majoranaOp k (evenMajoranaIdx β); set o₂ := majoranaOp k (oddMajoranaIdx β)
  have hev : evenMajoranaIdx α = evenMajoranaIdx β ↔ α = β := by simp [evenMajoranaIdx, Fin.ext_iff]
  have hodd : oddMajoranaIdx α = oddMajoranaIdx β ↔ α = β := by simp [oddMajoranaIdx, Fin.ext_iff]
  have h1 : e₁ * e₂ + e₂ * e₁ = if j = k ∧ α = β then (2 : ℂ) • 1 else 0 := by
    rw [show e₁ * e₂ + e₂ * e₁ = _ from majoranaOp_car j k _ _]; simp only [hev]
  have h2 : o₁ * o₂ + o₂ * o₁ = if j = k ∧ α = β then (2 : ℂ) • 1 else 0 := by
    rw [show o₁ * o₂ + o₂ * o₁ = _ from majoranaOp_car j k _ _]; simp only [hodd]
  have h3 : e₁ * o₂ + o₂ * e₁ = 0 := majoranaOp_anticommute fun h ↦ by
    have := congrArg (fun t ↦ t.2.val) h; simp [evenMajoranaIdx, oddMajoranaIdx] at this; omega
  have h4 : o₁ * e₂ + e₂ * o₁ = 0 := majoranaOp_anticommute fun h ↦ by
    have := congrArg (fun t ↦ t.2.val) h; simp [evenMajoranaIdx, oddMajoranaIdx] at this; omega
  have hexp : ((1 / 2 : ℂ) • (e₁ + c₁ • o₁)) * ((1 / 2 : ℂ) • (e₂ + c₂ • o₂)) +
      ((1 / 2 : ℂ) • (e₂ + c₂ • o₂)) * ((1 / 2 : ℂ) • (e₁ + c₁ • o₁)) =
      (1 / 4 : ℂ) • ((e₁ * e₂ + e₂ * e₁) + (c₁ * c₂) • (o₁ * o₂ + o₂ * o₁) +
        c₂ • (e₁ * o₂ + o₂ * e₁) + c₁ • (o₁ * e₂ + e₂ * o₁)) := by
    ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, h1, h2, h3, h4]; split_ifs <;> simp only [smul_zero, add_zero, smul_smul, ← add_smul]
  · congr 1; ring
theorem fermionAnnihilate_anticommute (j k : V) (α β : Fin p) :
    fermionAnnihilate j α * fermionAnnihilate k β +
      fermionAnnihilate k β * fermionAnnihilate j α = 0 := by
  rw [fermionAnnihilate, fermionAnnihilate, majorana_comb_car]; simp [Complex.I_mul_I]
theorem fermionAnnihilate_create_car (j k : V) (α β : Fin p) :
    fermionAnnihilate j α * fermionCreate k β + fermionCreate k β * fermionAnnihilate j α =
      if j = k ∧ α = β then 1 else 0 := by
  rw [fermionAnnihilate, fermionCreate_eq, show majoranaOp k (evenMajoranaIdx β) -
    Complex.I • majoranaOp k (oddMajoranaIdx β) = majoranaOp k (evenMajoranaIdx β) +
    (-Complex.I) • majoranaOp k (oddMajoranaIdx β) by rw [neg_smul, sub_eq_add_neg],
    majorana_comb_car, show (1 + Complex.I * -Complex.I) / 2 = (1 : ℂ) by
      ring_nf; simp [Complex.I_sq]; norm_num, one_smul]
theorem fermionNumber_isHermitian (j : V) (α : Fin p) : (fermionNumber j α).IsHermitian := by
  simp [fermionNumber, fermionCreate, Matrix.IsHermitian]
theorem fermionNumber_mul_self (j : V) (α : Fin p) :
    fermionNumber j α * fermionNumber j α = fermionNumber j α := by
  set f := fermionAnnihilate j α; set fd := fermionCreate j α
  have hcar : f * fd + fd * f = 1 := by simpa using fermionAnnihilate_create_car j j α α
  have hsq : f * f = 0 := (smul_eq_zero.mp (show (2 : ℂ) • (f * f) = 0 by
    rw [two_smul]; exact fermionAnnihilate_anticommute j j α α)).resolve_left two_ne_zero
  calc fermionNumber j α * fermionNumber j α = fd * (f * fd) * f := by
        simp only [fermionNumber, f, fd, Matrix.mul_assoc]
    _ = fd * (1 - fd * f) * f := by rw [eq_sub_of_add_eq hcar]
    _ = fd * f - fd * fd * (f * f) := by noncomm_ring
    _ = fermionNumber j α := by rw [hsq, Matrix.mul_zero, sub_zero]; rfl

/-! ### Section 2: Local Parity, Monomials, Orthogonality, Expansion, and Parseval -/

/-- Local parity operator `P_j = (-i)^p ∏_α m_j^{2α} m_j^{2α+1}` at site `j` (Eq. 296). -/
def localParity (j : V) : Matrix (FockConfig V p) (FockConfig V p) ℂ :=
  (-Complex.I) ^ p • (List.finRange p).foldr
    (fun α acc ↦ majoranaOp j (evenMajoranaIdx α) * majoranaOp j (oddMajoranaIdx α) * acc) 1

private lemma majoranaOp_even_mul_odd_apply (j : V) (α : Fin p) (x y : FockConfig V p) :
    (majoranaOp j (evenMajoranaIdx α) * majoranaOp j (oddMajoranaIdx α)) x y =
      if x = y then (if x j α then -Complex.I else Complex.I) else 0 := by
  have hev : majoranaMode (evenMajoranaIdx α) = α := by ext; simp [majoranaMode, evenMajoranaIdx]
  have hodd : majoranaMode (oddMajoranaIdx α) = α := by
    ext; simp [majoranaMode, oddMajoranaIdx]; omega
  rw [majoranaOp_mul_apply, hev, hodd, flipMode_flipMode]
  by_cases h : x = y
  · subst h
    have hjw : jwSign j α (flipMode j α x) = jwSign j α x := by rw [jwSign_flipMode]; simp
    simp only [ite_true, hjw, show decide ((evenMajoranaIdx α).val % 2 = 1) = false by
      simp [evenMajoranaIdx], show decide ((oddMajoranaIdx α).val % 2 = 1) = true by
      simp [oddMajoranaIdx], flipMode_apply_self, majoranaPhase]
    cases x j α <;> simp [← mul_assoc, jwSign_mul_self]
  · simp [h, Ne.symm h]

theorem localParity_apply (j : V) (x y : FockConfig V p) :
    localParity j x y = if x = y then siteParitySign (x j) else 0 := by
  have hfold : ∀ (l : List (Fin p)) (x y : FockConfig V p),
      ((-Complex.I) ^ l.length • l.foldr (fun α acc ↦ majoranaOp j (evenMajoranaIdx α) *
          majoranaOp j (oddMajoranaIdx α) * acc) (1 : Matrix (FockConfig V p) _ ℂ)) x y =
        if x = y then (l.map fun α ↦ if x j α then (-1 : ℂ) else 1).prod else 0 := by
    intro l; induction l with
    | nil => intro x y; simp [Matrix.one_apply]
    | cons α l ih =>
      intro x y
      simp only [List.length_cons, pow_succ', List.foldr_cons, Matrix.smul_apply, smul_eq_mul,
        List.map_cons, List.prod_cons]
      rw [Matrix.mul_apply, Finset.sum_eq_single x]
      · rw [majoranaOp_even_mul_odd_apply]; simp only [ite_true]
        have ih' := ih x y; simp only [Matrix.smul_apply, smul_eq_mul] at ih'
        rw [mul_mul_mul_comm, ih']
        cases x j α <;> split_ifs <;> simp [Complex.I_mul_I]
      · intro z _ hz; rw [majoranaOp_even_mul_odd_apply]; simp [Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ x) h
  have h := hfold (List.finRange p) x y; rw [List.length_finRange] at h
  simpa only [localParity, siteParitySign, Fin.prod_univ_def] using h
theorem localParity_eq_diagonal (j : V) :
    localParity (p := p) j = Matrix.diagonal fun x : FockConfig V p ↦ siteParitySign (x j) := by
  ext x y; rw [localParity_apply, Matrix.diagonal_apply]
theorem localParity_isHermitian (j : V) : (localParity (p := p) j).IsHermitian := by
  rw [localParity_eq_diagonal, Matrix.isHermitian_diagonal_iff]; intro; exact star_siteParitySign _
theorem localParity_mul_self (j : V) : localParity (p := p) j * localParity j = 1 := by
  ext x y; simp only [localParity_eq_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply, siteParitySign_mul_self]
theorem commute_localParity (j k : V) : Commute (localParity (p := p) j) (localParity k) := by
  simp only [Commute, SemiconjBy, localParity_eq_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext x; exact mul_comm _ _
theorem localParity_conj_majoranaOp (j k : V) (γ : Fin (2 * p)) :
    localParity j * majoranaOp k γ * localParity j =
      if j = k then -majoranaOp k γ else majoranaOp k γ := by
  ext x y
  simp only [localParity_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, majoranaOp_apply]
  by_cases hy : y = flipMode k (majoranaMode γ) x
  · subst hy; rw [siteParitySign_flipMode]
    by_cases hjk : j = k
    · subst hjk; simp only [ite_true, Matrix.neg_apply, majoranaOp_apply]
      linear_combination -(siteParitySign_mul_self (x j)) * (jwSign j (majoranaMode γ) x *
        majoranaPhase (decide (γ.val % 2 = 1)) (x j (majoranaMode γ)))
    · simp only [hjk, ite_false, majoranaOp_apply, ite_true]
      linear_combination (siteParitySign_mul_self (x j)) * (jwSign k (majoranaMode γ) x *
        majoranaPhase (decide (γ.val % 2 = 1)) (x k (majoranaMode γ)))
  · split_ifs <;> simp [majoranaOp_apply, hy]

private lemma list_map_sort_prod {α : Type*} [Fintype α] [LinearOrder α] (f : α → ℂ) :
    (((Finset.univ : Finset α).sort (· ≤ ·)).map f).prod = ∏ a : α, f a := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
/-- Total fermion parity operator `P = ∏_{j ∈ V} P_j`. -/
def totalParity : Matrix (FockConfig V p) (FockConfig V p) ℂ :=
  (((Finset.univ : Finset V).sort (· ≤ ·)).map localParity).prod
theorem totalParity_eq_diagonal :
    totalParity (V := V) (p := p) = Matrix.diagonal fun x ↦ ∏ j : V, siteParitySign (x j) := by
  have hprod : ∀ l : List V, (l.map (localParity (V := V) (p := p))).prod =
      Matrix.diagonal fun x ↦ (l.map fun j ↦ siteParitySign (x j)).prod := fun l ↦ by
    induction l with
    | nil => ext x y; simp [Matrix.diagonal_apply, Matrix.one_apply]
    | cons j l ih =>
      rw [List.map_cons, List.prod_cons, ih, localParity_eq_diagonal,
        Matrix.diagonal_mul_diagonal]; rfl
  rw [totalParity, hprod]; congr 1; ext x; exact list_map_sort_prod _
theorem totalParity_mul_self : totalParity (V := V) (p := p) * totalParity = 1 := by
  ext x y; simp only [totalParity_eq_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun _ _ ↦ siteParitySign_mul_self _
  · rfl
theorem totalParity_isHermitian : (totalParity (V := V) (p := p)).IsHermitian := by
  rw [totalParity_eq_diagonal, Matrix.isHermitian_diagonal_iff]; intro x
  rw [IsSelfAdjoint, star_prod]; exact Finset.prod_congr rfl fun _ _ ↦ star_siteParitySign _
theorem totalParity_conj_majoranaOp (j : V) (γ : Fin (2 * p)) :
    totalParity * majoranaOp j γ * totalParity = -majoranaOp j γ := by
  ext x y; simp only [totalParity_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.neg_apply, majoranaOp_apply]
  split_ifs with hy
  · subst hy
    have hp : (∏ k : V, siteParitySign (x k)) *
        (∏ k : V, siteParitySign (flipMode j (majoranaMode γ) x k)) = -1 := by
      rw [← Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        Finset.prod_eq_one fun k hk ↦ by
          simp [siteParitySign_flipMode, (Finset.mem_erase.mp hk).1], mul_one,
        siteParitySign_flipMode]; simp
    linear_combination hp * (jwSign j (majoranaMode γ) x *
      majoranaPhase (decide (γ.val % 2 = 1)) (x j (majoranaMode γ)))
  · simp

/-- Ordered product of Majorana operators along a list of `(site, index)` pairs. -/
def majoranaProd (l : List (V × Fin (2 * p))) : Matrix (FockConfig V p) (FockConfig V p) ℂ :=
  (l.map fun a ↦ majoranaOp a.1 a.2).prod
theorem majoranaProd_nil : majoranaProd (V := V) (p := p) [] = 1 := by rfl
theorem majoranaProd_cons (a : V × Fin (2 * p)) (l : List (V × Fin (2 * p))) :
    majoranaProd (a :: l) = majoranaOp a.1 a.2 * majoranaProd l := by rfl
theorem majoranaProd_append (l₁ l₂ : List (V × Fin (2 * p))) :
    majoranaProd (l₁ ++ l₂) = majoranaProd l₁ * majoranaProd l₂ := by
  simp [majoranaProd, List.map_append, List.prod_append]
/-- Lexicographically sorted list of `(site, index)` pairs in `I`. -/
def lexList (I : Finset (V × Fin (2 * p))) : List (V × Fin (2 * p)) :=
  ((I.image toLex).sort (· ≤ ·)).map ofLex
omit [Fintype V] in
theorem mem_lexList (I : Finset (V × Fin (2 * p))) (a : V × Fin (2 * p)) :
    a ∈ lexList I ↔ a ∈ I := by
  simp only [lexList, List.mem_map, Finset.mem_sort, Finset.mem_image]
  exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hba⟩ ↦ by rw [ofLex_toLex] at hba; rwa [← hba],
    fun ha ↦ ⟨toLex a, ⟨a, ha, rfl⟩, ofLex_toLex a⟩⟩
omit [Fintype V] in
theorem nodup_lexList (I : Finset (V × Fin (2 * p))) : (lexList I).Nodup :=
  ((I.image toLex).sort_nodup (· ≤ ·)).map fun _ _ h ↦ ofLex.injective h
omit [Fintype V] in
theorem length_lexList (I : Finset (V × Fin (2 * p))) : (lexList I).length = I.card := by
  rw [lexList, List.length_map, Finset.length_sort,
    Finset.card_image_of_injective _ toLex.injective]
omit [Fintype V] in
theorem pairwise_lexList (I : Finset (V × Fin (2 * p))) :
    (lexList I).Pairwise (fun a b ↦ toLex a ≤ toLex b) := by
  simpa [lexList] using ((I.image toLex).pairwise_sort (· ≤ ·)).map ofLex fun _ _ h ↦ by
    simpa using h
/-- Single-site ordered Majorana monomial `∏_{γ ∈ J} m_j^γ`. -/
def siteMonomial (j : V) (J : Finset (Fin (2 * p))) :
    Matrix (FockConfig V p) (FockConfig V p) ℂ := majoranaProd ((J.sort (· ≤ ·)).map (j, ·))
/-- Global lexicographically ordered Majorana monomial `∏_{(j,γ) ∈ I} m_j^γ`. -/
def majoranaMonomial (I : Finset (V × Fin (2 * p))) :
    Matrix (FockConfig V p) (FockConfig V p) ℂ := majoranaProd (lexList I)
theorem majoranaMonomial_eq (I : Finset (V × Fin (2 * p))) :
    majoranaMonomial I = majoranaProd (lexList I) := by rfl

theorem majoranaProd_conjTranspose_mul_self :
    ∀ l : List (V × Fin (2 * p)), (majoranaProd l)ᴴ * majoranaProd l = 1
  | [] => by simp [majoranaProd_nil]
  | a :: l => by
    rw [majoranaProd_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (majoranaOp a.1 a.2)ᴴ, (majoranaOp_isHermitian _ _).eq,
      majoranaOp_mul_self, Matrix.one_mul, majoranaProd_conjTranspose_mul_self l]
private lemma majoranaOp_mul_majoranaProd (a : V × Fin (2 * p)) :
    ∀ l : List (V × Fin (2 * p)), a ∉ l →
    majoranaOp a.1 a.2 * majoranaProd l =
      ((-1 : ℂ) ^ l.length) • (majoranaProd l * majoranaOp a.1 a.2)
  | [], _ => by simp [majoranaProd_nil]
  | b :: l, hnot => by
    have hab : (a.1, a.2) ≠ (b.1, b.2) := fun h ↦ hnot (by cases a; cases b; simp at h; simp [h])
    rw [majoranaProd_cons, List.length_cons, pow_succ, ← Matrix.mul_assoc,
      eq_neg_of_add_eq_zero_left (majoranaOp_anticommute hab), Matrix.neg_mul, Matrix.mul_assoc,
      majoranaOp_mul_majoranaProd a l fun h ↦ hnot (List.mem_cons_of_mem _ h),
      Matrix.mul_smul, ← neg_smul, neg_eq_neg_one_mul, mul_comm (-1 : ℂ), Matrix.mul_assoc]
private lemma majoranaProd_conjTranspose_of_nodup :
    ∀ l : List (V × Fin (2 * p)), l.Nodup →
    (majoranaProd l)ᴴ = ((-1 : ℂ) ^ (l.length * (l.length - 1) / 2)) • majoranaProd l
  | [], _ => by simp [majoranaProd_nil]
  | a :: l, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨ha, hndl⟩
    have hc' : majoranaProd l * majoranaOp a.1 a.2 =
        ((-1 : ℂ) ^ l.length) • (majoranaOp a.1 a.2 * majoranaProd l) := by
      rw [majoranaOp_mul_majoranaProd a l ha, smul_smul, ← mul_pow]; norm_num
    have hexp : l.length * (l.length - 1) / 2 + l.length = (l.length + 1) * l.length / 2 := by
      rw [← Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
      congr 1; cases l.length <;> simp [Nat.mul_add, Nat.add_mul]; ring
    rw [majoranaProd_cons, Matrix.conjTranspose_mul, (majoranaOp_isHermitian _ _).eq,
      majoranaProd_conjTranspose_of_nodup l hndl, Matrix.smul_mul, hc', smul_smul, ← pow_add,
      List.length_cons, Nat.add_sub_cancel, hexp]
private lemma majoranaProd_mul_comm_of_disjoint :
    ∀ l₁ l₂ : List (V × Fin (2 * p)), (∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b) →
    majoranaProd l₁ * majoranaProd l₂ =
      ((-1 : ℂ) ^ (l₁.length * l₂.length)) • (majoranaProd l₂ * majoranaProd l₁)
  | [], _, _ => by simp [majoranaProd_nil]
  | a :: l₁, l₂, hdisj => by
    have ha : a ∉ l₂ := fun hm ↦ hdisj a List.mem_cons_self a hm rfl
    rw [majoranaProd_cons, show (a :: l₁).length * l₂.length = l₁.length * l₂.length + l₂.length by
        simp [Nat.add_mul], Matrix.mul_assoc,
      majoranaProd_mul_comm_of_disjoint l₁ l₂ fun x hx ↦ hdisj x (List.mem_cons_of_mem _ hx),
      Matrix.mul_smul, ← Matrix.mul_assoc, majoranaOp_mul_majoranaProd a l₂ ha, Matrix.smul_mul,
      smul_smul, ← pow_add, Matrix.mul_assoc]
private lemma conj_majoranaProd_of_pred {U : Matrix (FockConfig V p) (FockConfig V p) ℂ}
    (hU : U * U = 1) (P : V × Fin (2 * p) → Prop) [DecidablePred P]
    (hconj : ∀ a, U * majoranaOp a.1 a.2 * U = (if P a then (-1 : ℂ) else 1) • majoranaOp a.1 a.2) :
    ∀ l : List (V × Fin (2 * p)),
      U * majoranaProd l * U = ((-1 : ℂ) ^ (l.filter fun a ↦ decide (P a)).length) • majoranaProd l
  | [] => by simp [majoranaProd_nil, hU]
  | a :: l => by
    rw [majoranaProd_cons, List.filter_cons, show U * (majoranaOp a.1 a.2 * majoranaProd l) * U =
        (U * majoranaOp a.1 a.2 * U) * (U * majoranaProd l * U) by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U U, hU, Matrix.one_mul],
      hconj, conj_majoranaProd_of_pred hU P hconj l, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    by_cases hP : P a <;> simp [hP, pow_succ']
private lemma conj_majoranaMonomial_of_pred {U : Matrix (FockConfig V p) (FockConfig V p) ℂ}
    (hU : U * U = 1) (P : V × Fin (2 * p) → Prop) [DecidablePred P]
    (hconj : ∀ a, U * majoranaOp a.1 a.2 * U = (if P a then (-1 : ℂ) else 1) • majoranaOp a.1 a.2)
    (I : Finset (V × Fin (2 * p))) :
    U * majoranaMonomial I * U = ((-1 : ℂ) ^ (I.filter P).card) • majoranaMonomial I := by
  rw [majoranaMonomial, conj_majoranaProd_of_pred hU P hconj,
    ← List.toFinset_card_of_nodup ((nodup_lexList I).filter _)]
  congr 2; congr 1; ext a; simp [mem_lexList]
theorem localParity_conj_majoranaMonomial (j : V) (I : Finset (V × Fin (2 * p))) :
    localParity j * majoranaMonomial I * localParity j =
      ((-1 : ℂ) ^ (I.filter (·.1 = j)).card) • majoranaMonomial I :=
  conj_majoranaMonomial_of_pred (localParity_mul_self j) (·.1 = j)
    (fun a ↦ by rw [localParity_conj_majoranaOp]; by_cases h : a.1 = j <;> simp [h, Ne.symm]) I
private lemma trace_eq_zero_of_conj_neg {n : Type*} [Fintype n] [DecidableEq n]
    {U M : Matrix n n ℂ} (hU : U * U = 1) (hneg : U * M * U = -M) : M.trace = 0 := by
  have h1 : M.trace = (U * M * U).trace := by rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]
  rw [hneg, Matrix.trace_neg] at h1
  exact (mul_eq_zero.mp (show (2 : ℂ) * M.trace = 0 by linear_combination h1)).resolve_left
    two_ne_zero
theorem siteMonomial_conjTranspose (j : V) (J : Finset (Fin (2 * p))) :
    (siteMonomial j J)ᴴ = ((-1 : ℂ) ^ (J.card * (J.card - 1) / 2)) • siteMonomial j J := by
  simpa [siteMonomial, Finset.length_sort] using majoranaProd_conjTranspose_of_nodup _
    ((J.sort_nodup (· ≤ ·)).map fun _ _ h ↦ (Prod.mk.inj h).2)
theorem siteMonomial_conjTranspose_mul_self (j : V) (J : Finset (Fin (2 * p))) :
    (siteMonomial j J)ᴴ * siteMonomial j J = 1 := majoranaProd_conjTranspose_mul_self _
theorem siteMonomial_mul_self (j : V) (J : Finset (Fin (2 * p))) :
    siteMonomial j J * siteMonomial j J = ((-1 : ℂ) ^ (J.card * (J.card - 1) / 2)) • 1 := by
  have h := siteMonomial_conjTranspose_mul_self j J
  rw [siteMonomial_conjTranspose, Matrix.smul_mul] at h
  simpa [smul_smul, ← mul_pow] using
    congrArg (fun M ↦ ((-1 : ℂ) ^ (J.card * (J.card - 1) / 2)) • M) h
theorem l2_opNorm_siteMonomial (j : V) (J : Finset (Fin (2 * p))) : ‖siteMonomial j J‖ = 1 :=
  l2_opNorm_of_unitary (siteMonomial_conjTranspose_mul_self j J)
theorem siteMonomial_comm_or_anticomm {j k : V} (hjk : j ≠ k) (J K : Finset (Fin (2 * p))) :
    siteMonomial j J * siteMonomial k K =
      ((-1 : ℂ) ^ (J.card * K.card)) • (siteMonomial k K * siteMonomial j J) := by
  have hdisj : ∀ a ∈ (J.sort (· ≤ ·)).map (j, ·), ∀ b ∈ (K.sort (· ≤ ·)).map (k, ·), a ≠ b := by
    rintro a ha b hb rfl; rw [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩; rcases hb with ⟨_, _, h⟩; exact hjk (Prod.mk.inj h).1.symm
  simpa [siteMonomial, Finset.length_sort] using majoranaProd_mul_comm_of_disjoint _ _ hdisj
theorem majoranaMonomial_conjTranspose_mul_self (I : Finset (V × Fin (2 * p))) :
    (majoranaMonomial I)ᴴ * majoranaMonomial I = 1 := majoranaProd_conjTranspose_mul_self _
theorem majoranaMonomial_conjTranspose (I : Finset (V × Fin (2 * p))) :
    (majoranaMonomial I)ᴴ = ((-1 : ℂ) ^ (I.card * (I.card - 1) / 2)) • majoranaMonomial I := by
  simpa [majoranaMonomial, length_lexList] using
    majoranaProd_conjTranspose_of_nodup (lexList I) (nodup_lexList I)

theorem trace_conjTranspose_majoranaMonomial_mul (I I' : Finset (V × Fin (2 * p))) :
    ((majoranaMonomial I)ᴴ * majoranaMonomial I').trace =
      if I = I' then (2 ^ (p * Fintype.card V) : ℂ) else 0 := by
  by_cases hII' : I = I'
  · subst hII'
    simp only [ite_true, majoranaMonomial_conjTranspose_mul_self, Matrix.trace_one, card_fockConfig]
    push_cast; rfl
  · simp only [hII', ite_false]
    rw [majoranaMonomial_conjTranspose, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    suffices h0 : (majoranaMonomial I * majoranaMonomial I').trace = 0 by rw [h0, mul_zero]
    have hmc : ∀ {U A B : Matrix (FockConfig V p) (FockConfig V p) ℂ}, U * U = 1 →
        U * (A * B) * U = (U * A * U) * (U * B * U) := fun {U _ _} hU ↦ by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U U, hU, Matrix.one_mul]
    rcases Nat.even_or_odd (I.card + I'.card) with ⟨k, hk⟩ | hodd
    · have ⟨a, ha⟩ : ∃ a, (a ∈ I) ≠ (a ∈ I') := by
        by_contra hall; push Not at hall; exact hII' (Finset.ext fun a ↦ eq_iff_iff.mp (hall a))
      refine trace_eq_zero_of_conj_neg (majoranaOp_mul_self a.1 a.2) ?_
      have hconj : ∀ S, majoranaOp a.1 a.2 * majoranaMonomial S * majoranaOp a.1 a.2 =
          ((-1 : ℂ) ^ (S.filter (· ≠ a)).card) • majoranaMonomial S :=
        conj_majoranaMonomial_of_pred (majoranaOp_mul_self a.1 a.2) (· ≠ a) fun b ↦ by
          by_cases hab : b = a
          · subst hab; rw [majoranaOp_mul_self, Matrix.one_mul]; simp
          · simp only [ne_eq, hab, not_false_eq_true, ite_true, neg_one_smul]
            rw [eq_neg_of_add_eq_zero_left (majoranaOp_anticommute (Ne.symm hab)),
              Matrix.neg_mul, Matrix.mul_assoc, majoranaOp_mul_self, Matrix.mul_one]
      have hcf : ∀ S : Finset (V × Fin (2 * p)),
          (S.filter (· ≠ a)).card = if a ∈ S then S.card - 1 else S.card := fun S ↦ by
        rw [show S.filter (· ≠ a) = S.erase a by ext x; simp [and_comm]]
        split_ifs with h
        · exact Finset.card_erase_of_mem h
        · rw [Finset.erase_eq_of_notMem h]
      rw [hmc (majoranaOp_mul_self a.1 a.2), hconj I, hconj I', Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← pow_add, hcf I, hcf I']
      have hodd' : Odd ((if a ∈ I then I.card - 1 else I.card) +
          (if a ∈ I' then I'.card - 1 else I'.card)) := by
        by_cases h1 : a ∈ I <;> by_cases h2 : a ∈ I'
        · exact absurd (eq_iff_iff.mpr ⟨fun _ ↦ h2, fun _ ↦ h1⟩) ha
        · have := Finset.card_pos.mpr ⟨a, h1⟩; simp only [h1, h2, ite_true, ite_false]
          exact ⟨k - 1, by omega⟩
        · have := Finset.card_pos.mpr ⟨a, h2⟩; simp only [h1, h2, ite_true, ite_false]
          exact ⟨k - 1, by omega⟩
        · exact absurd (eq_iff_iff.mpr ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩) ha
      rw [hodd'.neg_one_pow, neg_one_smul]
    · refine trace_eq_zero_of_conj_neg (totalParity_mul_self (V := V) (p := p)) ?_
      have ht : ∀ S, totalParity * majoranaMonomial S * totalParity =
          ((-1 : ℂ) ^ S.card) • majoranaMonomial S := fun S ↦ by
        simpa using conj_majoranaMonomial_of_pred (totalParity_mul_self (V := V) (p := p))
          (fun _ ↦ True) (fun _ ↦ by simp [totalParity_conj_majoranaOp]) S
      rw [hmc totalParity_mul_self, ht I, ht I', Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← pow_add, hodd.neg_one_pow, neg_one_smul]
theorem trace_majoranaMonomial (I : Finset (V × Fin (2 * p))) :
    (majoranaMonomial I).trace = if I = ∅ then (2 ^ (p * Fintype.card V) : ℂ) else 0 := by
  simpa [show majoranaMonomial (V := V) (p := p) ∅ = 1 by
    simp [majoranaMonomial, lexList, majoranaProd_nil], eq_comm] using
      trace_conjTranspose_majoranaMonomial_mul (V := V) (p := p) ∅ I

/-- Majorana expansion coefficient `c_I(A) = 2^{-p|V|} tr(m_I† A)` (Eq. `eq:DefObsExpansion`). -/
def majoranaCoeff (A : Matrix (FockConfig V p) (FockConfig V p) ℂ)
    (I : Finset (V × Fin (2 * p))) : ℂ :=
  ((2 ^ (p * Fintype.card V) : ℂ)⁻¹) * ((majoranaMonomial I)ᴴ * A).trace
private lemma trace_majoranaMonomial_mul_sum (c : Finset (V × Fin (2 * p)) → ℂ)
    (I : Finset (V × Fin (2 * p))) :
    ((majoranaMonomial I)ᴴ * ∑ J, c J • majoranaMonomial J).trace =
      c I * (2 ^ (p * Fintype.card V) : ℂ) := by
  rw [Matrix.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    trace_conjTranspose_majoranaMonomial_mul]
  rw [Finset.sum_eq_single I]
  · simp
  · intro J _ hJI; simp [hJI.symm]
  · intro h; exact absurd (Finset.mem_univ I) h
theorem linearIndependent_majoranaMonomial :
    LinearIndependent ℂ (majoranaMonomial (V := V) (p := p)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc I
  have htr : c I * (2 ^ (p * Fintype.card V) : ℂ) = 0 := by
    rw [← trace_majoranaMonomial_mul_sum c I, hc, Matrix.mul_zero, Matrix.trace_zero]
  exact (mul_eq_zero.mp htr).resolve_right (by positivity)
/-- Every operator on `FockConfig V p` expands uniquely in the Majorana monomial basis. -/
theorem eq_sum_majoranaCoeff_smul_majoranaMonomial
    (A : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    A = ∑ I : Finset (V × Fin (2 * p)), majoranaCoeff A I • majoranaMonomial I := by
  have hcard : Fintype.card (Finset (V × Fin (2 * p))) =
      Module.finrank ℂ (Matrix (FockConfig V p) (FockConfig V p) ℂ) := by
    rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Module.finrank_matrix,
      Module.finrank_self, mul_one, card_fockConfig, ← pow_add]; congr 1; ring
  let b := basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_majoranaMonomial (V := V) (p := p)) hcard
  have hexp : A = ∑ I, b.repr A I • majoranaMonomial I := by
    simpa [b, coe_basisOfLinearIndependentOfCardEqFinrank] using (b.sum_repr A).symm
  have hcoeff : ∀ I, b.repr A I = majoranaCoeff A I := fun I ↦ by
    have htr := congrArg (fun X ↦ ((majoranaMonomial I)ᴴ * X).trace) hexp
    rw [trace_majoranaMonomial_mul_sum] at htr
    have hD : (2 ^ (p * Fintype.card V) : ℂ) ≠ 0 := by positivity
    rw [majoranaCoeff, htr]; field_simp [hD]
  simpa only [hcoeff] using hexp
/-- Parseval identity for Majorana coefficients. -/
theorem sum_norm_sq_majoranaCoeff_eq (A : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    ∑ I : Finset (V × Fin (2 * p)), ‖majoranaCoeff A I‖ ^ 2 =
      (2 ^ (p * Fintype.card V) : ℝ)⁻¹ * Complex.re (Aᴴ * A).trace := by
  have htr : (Aᴴ * A).trace = (2 ^ (p * Fintype.card V) : ℂ) *
      ∑ I : Finset (V × Fin (2 * p)), (star (majoranaCoeff A I) * majoranaCoeff A I) := by
    conv_lhs => rw [eq_sum_majoranaCoeff_smul_majoranaMonomial A]
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      trace_conjTranspose_majoranaMonomial_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.sum_eq_single I]
    · simp; ring
    · intro J _ hJI; simp [hJI]
    · intro h; exact absurd (Finset.mem_univ I) h
  have hre : Complex.re (Aᴴ * A).trace =
      (2 ^ (p * Fintype.card V) : ℝ) * ∑ I, ‖majoranaCoeff A I‖ ^ 2 := by
    rw [htr, show (2 ^ (p * Fintype.card V) : ℂ) = ((2 ^ (p * Fintype.card V) : ℝ) : ℂ) by
      push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; exact Finset.sum_congr rfl fun I _ ↦ by
      simpa [Complex.star_def, Complex.normSq_eq_norm_sq, sq] using
        congrArg Complex.re (Complex.conj_mul' (majoranaCoeff A I))
  have hD : (2 ^ (p * Fintype.card V) : ℝ) ≠ 0 := by positivity
  rw [hre]; field_simp [hD]
theorem sum_norm_sq_majoranaCoeff_le_opNorm_sq (A : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    ∑ I : Finset (V × Fin (2 * p)), ‖majoranaCoeff A I‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  rw [sum_norm_sq_majoranaCoeff_eq]
  have h3 : ‖Aᴴ * A‖ = ‖A‖ ^ 2 := by
    have hc := CStarRing.norm_star_mul_self (x := A)
    rw [Matrix.star_eq_conjTranspose] at hc; linarith
  have hle : Complex.re (Aᴴ * A).trace ≤ (2 ^ (p * Fintype.card V) : ℝ) * ‖A‖ ^ 2 :=
    (Complex.re_le_norm _).trans ((Matrix.norm_trace_le_card_mul_l2_opNorm (Aᴴ * A)).trans
      (by rw [card_fockConfig, h3]; push_cast; rfl))
  have hD : 0 < (2 ^ (p * Fintype.card V) : ℝ) := by positivity
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hD.le)).trans_eq (by field_simp [hD.ne'])
theorem norm_majoranaCoeff_le_opNorm (A : Matrix (FockConfig V p) (FockConfig V p) ℂ)
    (I : Finset (V × Fin (2 * p))) : ‖majoranaCoeff A I‖ ≤ ‖A‖ := by
  have hsq : ‖majoranaCoeff A I‖ ^ 2 ≤ ‖A‖ ^ 2 :=
    (Finset.single_le_sum (f := fun J ↦ ‖majoranaCoeff A J‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ I)).trans (sum_norm_sq_majoranaCoeff_le_opNorm_sq A)
  nlinarith [norm_nonneg (majoranaCoeff A I), norm_nonneg A]

/-! ### Section 3: Physical Fermionic States and the Parity-Dephasing Channel `Ξ` -/

/-- A physical fermionic state is a density matrix commuting with global parity `totalParity`. -/
@[expose] def IsFermionicState (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) : Prop :=
  ρ.IsDensityMatrix ∧ Commute ρ totalParity

/-- Single-site parity-dephasing channel `Ξ_j(X) = (X + P_j X P_j) / 2` (Eq. 300). -/
def parityChannelSite (j : V) (X : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    Matrix (FockConfig V p) (FockConfig V p) ℂ :=
  (1 / 2 : ℂ) • (X + localParity j * X * localParity j)

/-- Single-site parity-dephasing channel acting on `Matrix (SiteConfig p) (SiteConfig p) ℂ`. -/
def parityChannelSiteSingle (A : Matrix (SiteConfig p) (SiteConfig p) ℂ) :
    Matrix (SiteConfig p) (SiteConfig p) ℂ :=
  Matrix.of fun a b ↦ ((1 + siteParitySign a * siteParitySign b) / 2) * A a b

theorem parityChannelSite_apply (j : V) (X : Matrix (FockConfig V p) (FockConfig V p) ℂ)
    (x y : FockConfig V p) :
    parityChannelSite j X x y =
      ((1 + siteParitySign (x j) * siteParitySign (y j)) / 2) * X x y := by
  simp only [parityChannelSite, Matrix.smul_apply, Matrix.add_apply, localParity_eq_diagonal,
    Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]; ring

theorem parityChannelSite_comm (j k : V) (X : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    parityChannelSite j (parityChannelSite k X) = parityChannelSite k (parityChannelSite j X) := by
  ext x y; simp only [parityChannelSite_apply]; ring

/-- Global parity-dephasing channel `Ξ = Ξ_1 ∘ … ∘ Ξ_N` (Eq. 301). -/
def parityChannel (X : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    Matrix (FockConfig V p) (FockConfig V p) ℂ :=
  ((Finset.univ : Finset V).sort (· ≤ ·)).foldr parityChannelSite X

theorem parityChannel_apply (X : Matrix (FockConfig V p) (FockConfig V p) ℂ)
    (x y : FockConfig V p) :
    parityChannel X x y =
      (∏ j : V, ((1 + siteParitySign (x j) * siteParitySign (y j)) / 2)) * X x y := by
  have hfold : ∀ l : List V, (l.foldr parityChannelSite X) x y =
      (l.map fun j ↦ (1 + siteParitySign (x j) * siteParitySign (y j)) / 2).prod * X x y := by
    intro l; induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.foldr_cons, parityChannelSite_apply, ih, List.map_cons, List.prod_cons,
        mul_assoc]
  rw [parityChannel, hfold, list_map_sort_prod]

theorem parityChannel_sum {ι : Type*} (S : Finset ι)
    (f : ι → Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    parityChannel (∑ i ∈ S, f i) = ∑ i ∈ S, parityChannel (f i) := by
  ext x y; simp only [parityChannel_apply, Matrix.sum_apply, Finset.mul_sum]

theorem parityChannel_smul (c : ℂ) (M : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    parityChannel (c • M) = c • parityChannel M := by
  ext x y; simp only [parityChannel_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Product of local parity operators selected by a bitmask `s : V → Bool`. -/
def prodParity (s : V → Bool) : Matrix (FockConfig V p) (FockConfig V p) ℂ :=
  Matrix.diagonal fun x ↦ ∏ j : V, if s j then siteParitySign (x j) else 1

omit [LinearOrder V] in
theorem prodParity_isHermitian (s : V → Bool) : (prodParity (V := V) (p := p) s).IsHermitian := by
  rw [prodParity, Matrix.isHermitian_diagonal_iff]; intro x; rw [IsSelfAdjoint, star_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by cases s j <;> simp

/-- Unitary-Kraus representation of `parityChannel`. -/
theorem parityChannel_eq_avg_prodParity (X : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    parityChannel X =
      (2 ^ Fintype.card V : ℂ)⁻¹ • ∑ s : V → Bool, prodParity s * X * prodParity s := by
  ext x y
  simp only [parityChannel_apply, Matrix.smul_apply, Matrix.sum_apply, prodParity,
    Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
  have hsum : (∑ s : V → Bool, (∏ j : V, if s j then siteParitySign (x j) else 1) * X x y *
        (∏ j : V, if s j then siteParitySign (y j) else 1)) =
      (∏ j : V, (1 + siteParitySign (x j) * siteParitySign (y j))) * X x y := by
    rw [show (∏ j : V, (1 + siteParitySign (x j) * siteParitySign (y j))) =
        ∑ s : V → Bool, ∏ j : V, if s j then siteParitySign (x j) * siteParitySign (y j) else 1 by
      simpa [Fintype.sum_bool, add_comm] using Fintype.prod_sum (fun j (b : Bool) ↦
        if b then siteParitySign (x j) * siteParitySign (y j) else (1 : ℂ)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hp : (∏ j : V, if s j then siteParitySign (x j) else 1) *
        (∏ j : V, if s j then siteParitySign (y j) else 1) =
        ∏ j : V, if s j then siteParitySign (x j) * siteParitySign (y j) else 1 := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by cases s j <;> simp
    rw [← hp]; ring
  rw [hsum, ← mul_assoc]; congr 1
  simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    inv_pow, mul_comm]

theorem parityChannel_posSemidef {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ}
    (hρ : ρ.PosSemidef) : (parityChannel ρ).PosSemidef := by
  rw [parityChannel_eq_avg_prodParity,
    show ((2 ^ Fintype.card V : ℂ)⁻¹) • (∑ s : V → Bool, prodParity s * ρ * prodParity s) =
      ((2 ^ Fintype.card V : ℝ)⁻¹) • (∑ s : V → Bool, prodParity s * ρ * prodParity s) by
      ext; simp [Complex.real_smul]]
  refine Matrix.PosSemidef.smul (Finset.sum_induction (p := Matrix.PosSemidef) _
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun s _ ↦ by
      simpa [(prodParity_isHermitian s).eq] using hρ.mul_mul_conjTranspose_same (prodParity s))
    (by positivity)

theorem trace_parityChannel (X : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    (parityChannel X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, parityChannel_apply, siteParitySign_mul_self]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_eq_one (fun _ _ ↦ by norm_num), one_mul]

theorem parityChannel_isFermionicState {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ}
    (hρ : ρ.IsDensityMatrix) : IsFermionicState (parityChannel ρ) := by
  refine ⟨Matrix.isDensityMatrix_iff.mpr
    ⟨parityChannel_posSemidef hρ.posSemidef, by rw [trace_parityChannel, hρ.trace]⟩, ?_⟩
  ext x y
  simp only [totalParity_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, parityChannel_apply]
  by_cases h : ∀ j : V, siteParitySign (x j) = siteParitySign (y j)
  · simp [h]; ring
  · push Not at h; obtain ⟨j₀, hj₀⟩ := h
    have hzero : (∏ j : V, ((1 + siteParitySign (x j) * siteParitySign (y j)) / 2)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by
        rcases siteParitySign_eq_one_or_neg_one (x j₀) with hx | hx <;>
          rcases siteParitySign_eq_one_or_neg_one (y j₀) with hy | hy <;>
          first | exact absurd (hx.trans hy.symm) hj₀ | (rw [hx, hy]; norm_num))
    simp [hzero]

theorem parityChannel_idem (X : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    parityChannel (parityChannel X) = parityChannel X := by
  ext x y; simp only [parityChannel_apply, ← mul_assoc, ← Finset.prod_mul_distrib]; congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rcases siteParitySign_eq_one_or_neg_one (x j) with hx | hx <;>
    rcases siteParitySign_eq_one_or_neg_one (y j) with hy | hy <;> rw [hx, hy] <;> norm_num

theorem parityChannel_majoranaProd (l : List (V × Fin (2 * p))) :
    parityChannel (majoranaProd l) =
      if ∀ j : V, Even (l.filter fun a ↦ decide (a.1 = j)).length then majoranaProd l else 0 := by
  have hsite : ∀ j : V, parityChannelSite j (majoranaProd l) =
      if Even (l.filter fun a ↦ decide (a.1 = j)).length then majoranaProd l else 0 := fun j ↦ by
    rw [parityChannelSite, conj_majoranaProd_of_pred (localParity_mul_self j) (·.1 = j)
      (fun a ↦ by rw [localParity_conj_majoranaOp]; by_cases h : a.1 = j <;> simp [h, Ne.symm])]
    rcases Nat.even_or_odd (l.filter fun a ↦ decide (a.1 = j)).length with he | ho
    · simp only [he, ite_true, he.neg_one_pow, one_smul]; ext x y; simp; ring
    · simp [Nat.not_even_iff_odd.mpr ho, ho.neg_one_pow]
  have hfold : ∀ L : List V, L.foldr parityChannelSite (majoranaProd l) =
      if ∀ j ∈ L, Even (l.filter fun a ↦ decide (a.1 = j)).length then majoranaProd l else 0 := by
    intro L; induction L with
    | nil => simp
    | cons j L ih =>
      simp only [List.foldr_cons, ih, List.mem_cons, forall_eq_or_imp]
      by_cases hL : ∀ k ∈ L, Even (l.filter fun a ↦ decide (a.1 = k)).length
      · simp only [eq_true hL, ite_true, and_true]; exact hsite j
      · simp only [hL, ite_false, and_false, parityChannelSite, Matrix.mul_zero, Matrix.zero_mul,
          add_zero, smul_zero]
  rw [parityChannel, hfold]; simp

theorem parityChannel_majoranaMonomial (I : Finset (V × Fin (2 * p))) :
    parityChannel (majoranaMonomial I) =
      if ∀ j : V, Even (I.filter (·.1 = j)).card then majoranaMonomial I else 0 := by
  have hlen : ∀ j : V, ((lexList I).filter fun a ↦ decide (a.1 = j)).length =
      (I.filter (·.1 = j)).card := fun j ↦ by
    rw [← List.toFinset_card_of_nodup ((nodup_lexList I).filter _)]; congr 1; ext a
    simp [mem_lexList]
  simpa only [majoranaMonomial, hlen] using parityChannel_majoranaProd (lexList I)

/-- An operator `A` is totally even iff `Ξ(A) = A` (Sec. 2, L307). -/
@[expose] def IsTotallyEven (A : Matrix (FockConfig V p) (FockConfig V p) ℂ) : Prop :=
  parityChannel A = A

theorem isTotallyEven_iff_majoranaCoeff (A : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    IsTotallyEven A ↔ ∀ I : Finset (V × Fin (2 * p)), majoranaCoeff A I ≠ 0 →
      ∀ j : V, Even (I.filter (·.1 = j)).card := by
  have hlin : parityChannel A = ∑ I : Finset (V × Fin (2 * p)),
      (if ∀ j : V, Even (I.filter (·.1 = j)).card then majoranaCoeff A I else 0) •
        majoranaMonomial I := by
    conv_lhs => rw [eq_sum_majoranaCoeff_smul_majoranaMonomial A]
    rw [parityChannel_sum]; refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [parityChannel_smul, parityChannel_majoranaMonomial]; split_ifs <;> simp
  constructor
  · intro hA I hne
    have htr := congrArg (fun X ↦ ((majoranaMonomial I)ᴴ * X).trace)
      (hlin.symm.trans (hA.trans (eq_sum_majoranaCoeff_smul_majoranaMonomial A)))
    rw [trace_majoranaMonomial_mul_sum, trace_majoranaMonomial_mul_sum] at htr
    have hcoeff := mul_right_cancel₀ (by positivity : (2 ^ (p * Fintype.card V) : ℂ) ≠ 0) htr
    by_contra hnot; simp only [hnot, ite_false] at hcoeff; exact hne hcoeff.symm
  · intro hall; rw [IsTotallyEven, hlin]
    conv_rhs => rw [eq_sum_majoranaCoeff_smul_majoranaMonomial A]
    refine Finset.sum_congr rfl fun I _ ↦ by by_cases h0 : majoranaCoeff A I = 0 <;> simp [h0, hall]

/-- An operator `A` is totally odd iff every monomial in its Majorana expansion has odd or zero
degree on every site (Sec. 2, L309). -/
@[expose] def IsTotallyOdd (A : Matrix (FockConfig V p) (FockConfig V p) ℂ) : Prop :=
  ∀ I : Finset (V × Fin (2 * p)), majoranaCoeff A I ≠ 0 →
    ∀ j : V, Odd (I.filter (·.1 = j)).card ∨ (I.filter (·.1 = j)).card = 0

private lemma majoranaMonomial_singleton (k : V) (γ : Fin (2 * p)) :
    majoranaMonomial ({(k, γ)} : Finset (V × Fin (2 * p))) = majoranaOp k γ := by
  simp [majoranaMonomial, lexList, majoranaProd]

private lemma majoranaCoeff_majoranaMonomial (I₀ I : Finset (V × Fin (2 * p))) :
    majoranaCoeff (majoranaMonomial I₀) I = if I = I₀ then 1 else 0 := by
  rw [majoranaCoeff, trace_conjTranspose_majoranaMonomial_mul]
  split_ifs with h
  · exact inv_mul_cancel₀ (by positivity)
  · simp

/-- Every Jordan–Wigner Majorana operator `majoranaOp k γ` is nonzero. -/
theorem majoranaOp_ne_zero (k : V) (γ : Fin (2 * p)) :
    majoranaOp (V := V) (p := p) k γ ≠ 0 := by
  intro h
  have h1 : (1 : Matrix (FockConfig V p) (FockConfig V p) ℂ) = 0 := by
    rw [← majoranaOp_mul_self k γ, h, Matrix.zero_mul]
  have h01 := congrFun (congrFun h1 (fun _ _ ↦ false)) (fun _ _ ↦ false)
  simp at h01

/-- Every single Jordan–Wigner Majorana operator `majoranaOp k γ` is totally odd. -/
theorem isTotallyOdd_majoranaOp (k : V) (γ : Fin (2 * p)) :
    IsTotallyOdd (majoranaOp k γ) := by
  intro I hI j
  rw [← majoranaMonomial_singleton, majoranaCoeff_majoranaMonomial] at hI
  have hIeq : I = {(k, γ)} := by
    by_contra hne; simp [hne] at hI
  subst hIeq
  by_cases hj : j = k
  · subst hj; left; simp [Finset.filter_singleton]
  · right; simp [Finset.filter_singleton, Ne.symm hj]

/-- Every single Jordan–Wigner Majorana operator `majoranaOp k γ` is not totally even. -/
theorem not_isTotallyEven_majoranaOp (k : V) (γ : Fin (2 * p)) :
    ¬ IsTotallyEven (majoranaOp k γ) := by
  intro h
  have h1 := (isTotallyEven_iff_majoranaCoeff _).mp h {(k, γ)}
    (by rw [← majoranaMonomial_singleton, majoranaCoeff_majoranaMonomial]; simp) k
  simp [Finset.filter_singleton] at h1

/-- Unconditional non-degenerate witness of a nonzero totally odd operator on two sites. -/
theorem exists_isTotallyOdd_ne_zero :
    ∃ A : Matrix (FockConfig (Fin 2) 1) (FockConfig (Fin 2) 1) ℂ,
      IsTotallyOdd A ∧ A ≠ 0 ∧ ¬ IsTotallyEven A :=
  ⟨majoranaOp (V := Fin 2) (p := 1) 0 0, isTotallyOdd_majoranaOp 0 0,
    majoranaOp_ne_zero 0 0, not_isTotallyEven_majoranaOp 0 0⟩

/-- Self-adjointness of `parityChannel` under the Hilbert–Schmidt trace pairing (Eq. 314). -/
theorem trace_parityChannel_mul (ρ A : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    (parityChannel ρ * A).trace = (ρ * parityChannel A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, parityChannel_apply]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [show (∏ j : V, ((1 + siteParitySign (x j) * siteParitySign (y j)) / 2)) =
    ∏ j : V, ((1 + siteParitySign (y j) * siteParitySign (x j)) / 2) from
      Finset.prod_congr rfl fun _ _ ↦ by ring]; ring

theorem trace_parityChannel_mul_of_isTotallyEven {ρ A : Matrix (FockConfig V p) (FockConfig V p) ℂ}
    (hA : IsTotallyEven A) : (parityChannel ρ * A).trace = (A * ρ).trace := by
  rw [trace_parityChannel_mul, hA, Matrix.trace_mul_comm]

theorem parityChannel_piKronecker (σ : V → Matrix (SiteConfig p) (SiteConfig p) ℂ) :
    parityChannel (Matrix.piKronecker σ) =
      Matrix.piKronecker (fun j ↦ parityChannelSiteSingle (σ j)) := by
  ext x y
  simp only [parityChannel_apply, Matrix.piKronecker_apply, parityChannelSiteSingle,
    Matrix.of_apply, Finset.prod_mul_distrib]

/-! ### Section 4: Fermionic Mode and Site Swaps -/

private def vGate {n : Type*} [Fintype n] [DecidableEq n] (x y : Matrix n n ℂ) : Matrix n n ℂ :=
  (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (1 + x * y)
private def zGate {n : Type*} [Fintype n] (a b : Matrix n n ℂ) : Matrix n n ℂ :=
  (-Complex.I) • (a * b)
private lemma mul_unitary {n : Type*} [Fintype n] [DecidableEq n] {U W : Matrix n n ℂ}
    (hU : U * Uᴴ = 1 ∧ Uᴴ * U = 1) (hW : W * Wᴴ = 1 ∧ Wᴴ * W = 1) :
    (U * W) * (U * W)ᴴ = 1 ∧ (U * W)ᴴ * (U * W) = 1 := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  exact ⟨by rw [← Matrix.mul_assoc W Wᴴ, hW.1, Matrix.one_mul, hU.1],
         by rw [← Matrix.mul_assoc Uᴴ U, hU.2, Matrix.one_mul, hW.2]⟩

private lemma majorana_pair_sq {a b : V × Fin (2 * p)} (hab : a ≠ b) :
    (majoranaOp a.1 a.2 * majoranaOp b.1 b.2) * (majoranaOp a.1 a.2 * majoranaOp b.1 b.2) = -1 := by
  set x := majoranaOp a.1 a.2; set y := majoranaOp b.1 b.2
  have hyx : y * x = -(x * y) := eq_neg_of_add_eq_zero_right (majoranaOp_anticommute hab)
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc y x y, hyx, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc x y y, ← Matrix.mul_assoc x x, majoranaOp_mul_self, Matrix.one_mul,
    majoranaOp_mul_self]

private lemma majorana_pair_comm_other {a b c : V × Fin (2 * p)} (hca : c ≠ a) (hcb : c ≠ b) :
    (majoranaOp a.1 a.2 * majoranaOp b.1 b.2) * majoranaOp c.1 c.2 =
      majoranaOp c.1 c.2 * (majoranaOp a.1 a.2 * majoranaOp b.1 b.2) := by
  rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_left (majoranaOp_anticommute (Ne.symm hcb)),
    Matrix.mul_neg, ← Matrix.mul_assoc,
    eq_neg_of_add_eq_zero_left (majoranaOp_anticommute (Ne.symm hca)), Matrix.neg_mul, neg_neg,
    Matrix.mul_assoc]

private lemma vGate_majorana_props {a b : V × Fin (2 * p)} (hab : a ≠ b) :
    let Vg := vGate (majoranaOp a.1 a.2) (majoranaOp b.1 b.2)
    Vg * Vgᴴ = 1 ∧ Vgᴴ * Vg = 1 ∧
      ∀ c : V × Fin (2 * p), Vg * majoranaOp c.1 c.2 * Vgᴴ =
        if c = a then -majoranaOp b.1 b.2 else if c = b then majoranaOp a.1 a.2
        else majoranaOp c.1 c.2 := by
  set x := majoranaOp a.1 a.2; set y := majoranaOp b.1 b.2
  have hx : xᴴ = x := (majoranaOp_isHermitian a.1 a.2).eq
  have hy : yᴴ = y := (majoranaOp_isHermitian b.1 b.2).eq
  have hx2 : x * x = 1 := majoranaOp_mul_self a.1 a.2
  have hy2 : y * y = 1 := majoranaOp_mul_self b.1 b.2
  have hyx : y * x = -(x * y) := eq_neg_of_add_eq_zero_right (majoranaOp_anticommute hab)
  have hxy2 : (x * y) * (x * y) = -1 := majorana_pair_sq hab
  have hsq2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hdag : (vGate x y)ᴴ = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (1 - x * y) := by
    simp only [vGate, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, hx, hy, hyx, star_inv₀, Complex.star_def, Complex.conj_ofReal,
      sub_eq_add_neg]
  have hU1 : vGate x y * (vGate x y)ᴴ = 1 := by
    rw [hdag, vGate, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq2,
      show (1 + x * y) * (1 - x * y) = (2 : ℂ) • 1 by
        rw [show (1 + x * y) * (1 - x * y) = 1 - (x * y) * (x * y) by noncomm_ring, hxy2,
          sub_neg_eq_add, two_smul], smul_smul]; norm_num
  have hU2 : (vGate x y)ᴴ * vGate x y = 1 := by
    rw [hdag, vGate, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq2,
      show (1 - x * y) * (1 + x * y) = (2 : ℂ) • 1 by
        rw [show (1 - x * y) * (1 + x * y) = 1 - (x * y) * (x * y) by noncomm_ring, hxy2,
          sub_neg_eq_add, two_smul], smul_smul]; norm_num
  refine ⟨hU1, hU2, fun c ↦ ?_⟩
  by_cases hca : c = a
  · subst hca; simp only [ite_true]
    rw [hdag, vGate, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq2,
      show (1 + x * y) * x = x - y by
        rw [show (1 + x * y) * x = x + x * (y * x) by noncomm_ring, hyx, Matrix.mul_neg,
          ← Matrix.mul_assoc, hx2, Matrix.one_mul]; abel,
      show (x - y) * (1 - x * y) = (-2 : ℂ) • y by
        rw [show (x - y) * (1 - x * y) = x - x * x * y - y + y * x * y by noncomm_ring, hx2,
          Matrix.one_mul, hyx, Matrix.neg_mul, Matrix.mul_assoc, hy2, Matrix.mul_one]; module,
      smul_smul]; norm_num
  · by_cases hcb : c = b
    · subst hcb; simp only [hca, ite_false, ite_true]
      rw [hdag, vGate, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq2,
        show (1 + x * y) * y = y + x by
          rw [show (1 + x * y) * y = y + x * (y * y) by noncomm_ring, hy2, Matrix.mul_one],
        show (y + x) * (1 - x * y) = (2 : ℂ) • x by
          rw [show (y + x) * (1 - x * y) = y - y * x * y + x - x * x * y by noncomm_ring, hx2,
            Matrix.one_mul, hyx, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc, hy2,
            Matrix.mul_one]; module, smul_smul]; norm_num
    · simp only [hca, hcb, ite_false]
      have hc : (x * y) * majoranaOp c.1 c.2 = majoranaOp c.1 c.2 * (x * y) :=
        majorana_pair_comm_other hca hcb
      rw [show vGate x y * majoranaOp c.1 c.2 = majoranaOp c.1 c.2 * vGate x y by
        simp only [vGate, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
          Matrix.one_mul, Matrix.mul_one, hc], Matrix.mul_assoc, hU1, Matrix.mul_one]

private lemma zGate_majorana_props {a b : V × Fin (2 * p)} (hab : a ≠ b) :
    let Zg := zGate (majoranaOp a.1 a.2) (majoranaOp b.1 b.2)
    Zg.IsHermitian ∧ Zg * Zg = 1 ∧
      ∀ c : V × Fin (2 * p), Zg * majoranaOp c.1 c.2 * Zg =
        if c = a ∨ c = b then -majoranaOp c.1 c.2 else majoranaOp c.1 c.2 := by
  set x := majoranaOp a.1 a.2; set y := majoranaOp b.1 b.2
  have hx : xᴴ = x := (majoranaOp_isHermitian a.1 a.2).eq
  have hy : yᴴ = y := (majoranaOp_isHermitian b.1 b.2).eq
  have hy2 : y * y = 1 := majoranaOp_mul_self b.1 b.2
  have hyx : y * x = -(x * y) := eq_neg_of_add_eq_zero_right (majoranaOp_anticommute hab)
  have hH : (zGate x y).IsHermitian := by
    rw [Matrix.IsHermitian, zGate, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hx, hy, hyx]
    simp [smul_neg, neg_smul]
  have h2 : zGate x y * zGate x y = 1 := by
    simp only [zGate, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show (-Complex.I) * (-Complex.I) = (-1 : ℂ) by simp [Complex.I_mul_I],
      majorana_pair_sq hab]; simp
  refine ⟨hH, h2, fun c ↦ ?_⟩
  by_cases hca : c = a
  · subst hca; simp only [true_or, ite_true]
    rw [show zGate x y * x = -(x * zGate x y) by
      simp only [zGate, Matrix.smul_mul, Matrix.mul_smul, ← smul_neg]
      rw [Matrix.mul_assoc, hyx, Matrix.mul_neg], Matrix.neg_mul, Matrix.mul_assoc, h2,
      Matrix.mul_one]
  · by_cases hcb : c = b
    · subst hcb; simp only [or_true, ite_true]
      rw [show zGate x y * y = -(y * zGate x y) by
        simp only [zGate, Matrix.smul_mul, Matrix.mul_smul, ← smul_neg]; congr 1
        rw [Matrix.mul_assoc, hy2, Matrix.mul_one, ← Matrix.mul_assoc, hyx, Matrix.neg_mul,
          Matrix.mul_assoc, hy2, Matrix.mul_one, neg_neg],
        Matrix.neg_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
    · simp only [hca, hcb, or_self, ite_false]
      have hc : (x * y) * majoranaOp c.1 c.2 = majoranaOp c.1 c.2 * (x * y) :=
        majorana_pair_comm_other hca hcb
      rw [show zGate x y * majoranaOp c.1 c.2 = majoranaOp c.1 c.2 * zGate x y by
        simp only [zGate, Matrix.smul_mul, Matrix.mul_smul, hc], Matrix.mul_assoc, h2,
        Matrix.mul_one]

/-- Even fermionic unitary swapping local mode `α` between sites `j` and `k`. -/
def fermionicModeSwap (j k : V) (α : Fin p) : Matrix (FockConfig V p) (FockConfig V p) ℂ :=
  if j = k then 1
  else zGate (majoranaOp k (evenMajoranaIdx α)) (majoranaOp k (oddMajoranaIdx α)) *
    vGate (majoranaOp j (evenMajoranaIdx α)) (majoranaOp k (evenMajoranaIdx α)) *
    vGate (majoranaOp j (oddMajoranaIdx α)) (majoranaOp k (oddMajoranaIdx α))

private lemma even_ne_odd (α : Fin p) : evenMajoranaIdx α ≠ oddMajoranaIdx α := fun h ↦ by
  have := congrArg Fin.val h; simp [evenMajoranaIdx, oddMajoranaIdx] at this

theorem fermionicModeSwap_unitary (j k : V) (α : Fin p) :
    fermionicModeSwap j k α * (fermionicModeSwap j k α)ᴴ = 1 ∧
      (fermionicModeSwap j k α)ᴴ * fermionicModeSwap j k α = 1 := by
  by_cases hjk : j = k
  · simp [fermionicModeSwap, hjk]
  · simp only [fermionicModeSwap, hjk, ite_false]
    have hz := zGate_majorana_props (V := V) (p := p) (a := (k, evenMajoranaIdx α))
      (b := (k, oddMajoranaIdx α)) (fun h ↦ even_ne_odd α (Prod.mk.inj h).2)
    have hv0 := vGate_majorana_props (V := V) (p := p) (a := (j, evenMajoranaIdx α))
      (b := (k, evenMajoranaIdx α)) (fun h ↦ hjk (Prod.mk.inj h).1)
    have hv1 := vGate_majorana_props (V := V) (p := p) (a := (j, oddMajoranaIdx α))
      (b := (k, oddMajoranaIdx α)) (fun h ↦ hjk (Prod.mk.inj h).1)
    exact mul_unitary (mul_unitary ⟨by rw [hz.1.eq, hz.2.1], by rw [hz.1.eq, hz.2.1]⟩
      ⟨hv0.1, hv0.2.1⟩) ⟨hv1.1, hv1.2.1⟩

theorem commute_fermionicModeSwap_totalParity (j k : V) (α : Fin p) :
    Commute (fermionicModeSwap j k α) totalParity := by
  have hpair : ∀ (a b : V × Fin (2 * p)),
      Commute (majoranaOp a.1 a.2 * majoranaOp b.1 b.2) totalParity := fun a b ↦ by
    have h : totalParity * (majoranaOp a.1 a.2 * majoranaOp b.1 b.2) * totalParity =
        majoranaOp a.1 a.2 * majoranaOp b.1 b.2 := by
      calc _ = (totalParity * majoranaOp a.1 a.2 * totalParity) *
            (totalParity * majoranaOp b.1 b.2 * totalParity) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc totalParity totalParity, totalParity_mul_self, Matrix.one_mul]
        _ = _ := by rw [totalParity_conj_majoranaOp, totalParity_conj_majoranaOp, neg_mul_neg]
    change (majoranaOp a.1 a.2 * majoranaOp b.1 b.2) * totalParity =
      totalParity * (majoranaOp a.1 a.2 * majoranaOp b.1 b.2)
    conv_rhs => rw [← h]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, totalParity_mul_self, Matrix.one_mul]
  by_cases hjk : j = k
  · simp [fermionicModeSwap, hjk]
  · simp only [fermionicModeSwap, hjk, ite_false, zGate, vGate]
    have hz := (hpair (k, evenMajoranaIdx α) (k, oddMajoranaIdx α)).smul_left (-Complex.I)
    have hv0 := ((Commute.one_left totalParity).add_left
      (hpair (j, evenMajoranaIdx α) (k, evenMajoranaIdx α))).smul_left (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
    have hv1 := ((Commute.one_left totalParity).add_left
      (hpair (j, oddMajoranaIdx α) (k, oddMajoranaIdx α))).smul_left (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
    exact (hz.mul_left hv0).mul_left hv1

theorem fermionicModeSwap_conj_majoranaOp (j k l : V) (α : Fin p) (γ : Fin (2 * p)) :
    fermionicModeSwap j k α * majoranaOp l γ * (fermionicModeSwap j k α)ᴴ =
      if majoranaMode γ = α then majoranaOp (Equiv.swap j k l) γ else majoranaOp l γ := by
  by_cases hjk : j = k
  · subst hjk; simp [fermionicModeSwap]
  · simp only [fermionicModeSwap, hjk, ite_false]
    have hz := zGate_majorana_props (V := V) (p := p) (a := (k, evenMajoranaIdx α))
      (b := (k, oddMajoranaIdx α)) (fun h ↦ even_ne_odd α (Prod.mk.inj h).2)
    have hv0 := vGate_majorana_props (V := V) (p := p) (a := (j, evenMajoranaIdx α))
      (b := (k, evenMajoranaIdx α)) (fun h ↦ hjk (Prod.mk.inj h).1)
    have hv1 := vGate_majorana_props (V := V) (p := p) (a := (j, oddMajoranaIdx α))
      (b := (k, oddMajoranaIdx α)) (fun h ↦ hjk (Prod.mk.inj h).1)
    set Z := zGate (majoranaOp k (evenMajoranaIdx α)) (majoranaOp k (oddMajoranaIdx α))
    set V0 := vGate (majoranaOp j (evenMajoranaIdx α)) (majoranaOp k (evenMajoranaIdx α))
    set V1 := vGate (majoranaOp j (oddMajoranaIdx α)) (majoranaOp k (oddMajoranaIdx α))
    rw [show Z * V0 * V1 * majoranaOp l γ * (Z * V0 * V1)ᴴ =
        Z * (V0 * (V1 * majoranaOp l γ * V1ᴴ) * V0ᴴ) * Z by
      simp only [Matrix.conjTranspose_mul, hz.1.eq, Matrix.mul_assoc]]
    by_cases hm : majoranaMode γ = α
    · simp only [hm, ite_true]
      have hγ : γ = evenMajoranaIdx α ∨ γ = oddMajoranaIdx α := by
        have hd : γ.val / 2 = α.val := congrArg Fin.val hm
        rcases Nat.mod_two_eq_zero_or_one γ.val with r | r
        · left; ext; simp [evenMajoranaIdx]; omega
        · right; ext; simp [oddMajoranaIdx]; omega
      rcases hγ with rfl | rfl
      · rw [hv1.2.2 (l, evenMajoranaIdx α)]
        simp only [Prod.mk.injEq, even_ne_odd α, and_false, ite_false]
        rw [hv0.2.2 (l, evenMajoranaIdx α)]; simp only [Prod.mk.injEq, and_true]
        split_ifs with hlj hlk
        · subst hlj; rw [Matrix.mul_neg, Matrix.neg_mul, hz.2.2 (k, evenMajoranaIdx α)]; simp
        · subst hlk; rw [hz.2.2 (j, evenMajoranaIdx α)]; simp [hjk]
        · rw [hz.2.2 (l, evenMajoranaIdx α)]; simp [hlk, Equiv.swap_apply_of_ne_of_ne hlj hlk]
      · rw [hv1.2.2 (l, oddMajoranaIdx α)]; simp only [Prod.mk.injEq, and_true]
        split_ifs with hlj hlk
        · subst hlj; rw [Matrix.mul_neg, Matrix.neg_mul, hv0.2.2 (k, oddMajoranaIdx α)]
          simp only [Prod.mk.injEq, (even_ne_odd α).symm, and_false, ite_false, Matrix.mul_neg,
            Matrix.neg_mul]
          rw [hz.2.2 (k, oddMajoranaIdx α)]; simp
        · subst hlk; rw [hv0.2.2 (j, oddMajoranaIdx α)]
          simp only [Prod.mk.injEq, (even_ne_odd α).symm, and_false, ite_false]
          rw [hz.2.2 (j, oddMajoranaIdx α)]; simp [hjk]
        · rw [hv0.2.2 (l, oddMajoranaIdx α)]
          simp only [Prod.mk.injEq, (even_ne_odd α).symm, and_false, ite_false]
          rw [hz.2.2 (l, oddMajoranaIdx α)]; simp [hlk, Equiv.swap_apply_of_ne_of_ne hlj hlk]
    · have hne_e : γ ≠ evenMajoranaIdx α := fun h ↦
        hm (by subst h; ext; simp [majoranaMode, evenMajoranaIdx])
      have hne_o : γ ≠ oddMajoranaIdx α := fun h ↦
        hm (by subst h; ext; simp [majoranaMode, oddMajoranaIdx]; omega)
      simp only [hm, ite_false]
      rw [hv1.2.2 (l, γ)]; simp only [Prod.mk.injEq, hne_o, and_false, ite_false]
      rw [hv0.2.2 (l, γ)]; simp only [Prod.mk.injEq, hne_e, and_false, ite_false]
      rw [hz.2.2 (l, γ)]; simp only [Prod.mk.injEq, hne_e, hne_o, and_false, or_self, ite_false]

/-- Even fermionic site-swap unitary exchanging all `p` modes of sites `j` and `k`. -/
def fermionicSiteSwap (j k : V) : Matrix (FockConfig V p) (FockConfig V p) ℂ :=
  ((List.finRange p).map (fermionicModeSwap j k)).prod

theorem fermionicSiteSwap_unitary (j k : V) :
    fermionicSiteSwap (V := V) (p := p) j k * (fermionicSiteSwap (V := V) (p := p) j k)ᴴ = 1 ∧
      (fermionicSiteSwap (V := V) (p := p) j k)ᴴ * fermionicSiteSwap (V := V) (p := p) j k = 1 := by
  have hprod : ∀ l : List (Fin p),
      (l.map (fermionicModeSwap (V := V) (p := p) j k)).prod *
        (l.map (fermionicModeSwap (V := V) (p := p) j k)).prodᴴ = 1 ∧
      (l.map (fermionicModeSwap (V := V) (p := p) j k)).prodᴴ *
        (l.map (fermionicModeSwap (V := V) (p := p) j k)).prod = 1 := fun l ↦ by
    induction l with
    | nil => simp
    | cons α l ih => exact mul_unitary (fermionicModeSwap_unitary j k α) ih
  exact hprod (List.finRange p)

theorem commute_fermionicSiteSwap_totalParity (j k : V) :
    Commute (fermionicSiteSwap (V := V) (p := p) j k) totalParity :=
  Commute.list_prod_left _ _ fun _ hM ↦ by
    rcases List.mem_map.mp hM with ⟨α, _, rfl⟩; exact commute_fermionicModeSwap_totalParity j k α

theorem fermionicSiteSwap_conj_majoranaOp (j k l : V) (γ : Fin (2 * p)) :
    fermionicSiteSwap j k * majoranaOp l γ * (fermionicSiteSwap j k)ᴴ =
      majoranaOp (Equiv.swap j k l) γ := by
  have hprod : ∀ L : List (Fin p), L.Nodup →
      (L.map (fermionicModeSwap (V := V) (p := p) j k)).prod * majoranaOp l γ *
        (L.map (fermionicModeSwap (V := V) (p := p) j k)).prodᴴ =
      if majoranaMode γ ∈ L then majoranaOp (Equiv.swap j k l) γ else majoranaOp l γ := fun L ↦ by
    induction L with
    | nil => intro _; simp
    | cons α L ih =>
      intro hnd; rcases List.nodup_cons.mp hnd with ⟨hαL, hL⟩
      simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul]
      rw [show fermionicModeSwap j k α * (L.map (fermionicModeSwap j k)).prod * majoranaOp l γ *
          ((L.map (fermionicModeSwap j k)).prodᴴ * (fermionicModeSwap j k α)ᴴ) =
          fermionicModeSwap j k α * ((L.map (fermionicModeSwap j k)).prod * majoranaOp l γ *
            (L.map (fermionicModeSwap j k)).prodᴴ) * (fermionicModeSwap j k α)ᴴ by
          simp only [Matrix.mul_assoc], ih hL]
      by_cases hmL : majoranaMode γ ∈ L
      · simp [hmL, show majoranaMode γ ≠ α from fun h ↦ hαL (h ▸ hmL),
          fermionicModeSwap_conj_majoranaOp]
      · simp only [hmL, ite_false, List.mem_cons, or_false]
        exact fermionicModeSwap_conj_majoranaOp j k l α γ
  simpa [fermionicSiteSwap] using hprod (List.finRange p) (List.nodup_finRange p)

end MajoranaAlgebra

end Papers.arxiv_2410_08322
