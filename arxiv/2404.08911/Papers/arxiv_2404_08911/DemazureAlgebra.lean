module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Weber, "Link patterns and elliptic
   Hecke algebra", arXiv:2404.08911, https://arxiv.org/abs/2404.08911, DOI:
   https://doi.org/10.1112/jlms.70648. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08911.ThetaDelta
public import TauCeti.GroupTheory.Coxeter.BraidEquivalence
public import TauCeti.GroupTheory.Coxeter.Matsumoto
public import TauCeti.GroupTheory.Coxeter.StrongExchange
public import TauCeti.GroupTheory.Perm.Coxeter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Elliptic Demazure Algebra, Purity, and Presentation Independence

Formalizes Sections 9, 11, and 12 of Andrzej Weber, *Link patterns and elliptic Hecke algebra*
(`arXiv:2404.08911`): elliptic Demazure operators `ellDemazure` and `ellDemazureBar`, distant
commutation, twisted braid and quadratic relations (Theorem `identities`), Weyl group
representation, erratum counterexample to the introductory braid display, purity and admissible
parameters (Lemma `wzor_na_nu` and its corollary), inversion cocycle `phiCocycle`, Tits downward
reduction, and presentation independence plus the bundle-type formula (Theorem `wyznaczenienu`).
All theorems are proved under standard Lean axioms.
-/

public section

open Complex EllipticDynamicalRMatrix TauCeti.BraidGroup
open scoped Real BigOperators Matrix

namespace Papers.arxiv_2404_08911

/-! ### 1. Permutation action and elliptic Demazure operators (Sections 9 and 11) -/

section PermAct
variable {m : ℕ} {α β : Type*}

/-- Left action of `Equiv.Perm (Fin m)` on `(Fin m → α) → β` by `(permAct w f) x = f (x ∘ w)`. -/
def permAct (w : Equiv.Perm (Fin m)) (f : (Fin m → α) → β) : (Fin m → α) → β := fun x ↦ f (x ∘ w)
theorem permAct_def (w : Equiv.Perm (Fin m)) (f : (Fin m → α) → β) (x : Fin m → α) :
    permAct w f x = f (x ∘ w) := by rfl
@[simp] theorem permAct_one (f : (Fin m → α) → β) : permAct (1 : Equiv.Perm (Fin m)) f = f := by
  ext x; simp [permAct_def]
theorem permAct_mul (u v : Equiv.Perm (Fin m)) (f : (Fin m → α) → β) :
    permAct (u * v) f = permAct u (permAct v f) := by ext x; simp [permAct_def]; rfl
@[simp] theorem permAct_transposition_self (i : Fin (m - 1)) (f : (Fin m → α) → β) :
    permAct (transposition i) (permAct (transposition i) f) = f := by
  rw [← permAct_mul, transposition_mul_self, permAct_one]

end PermAct

private theorem transposition_inv {m : ℕ} (i : Fin (m - 1)) :
    (transposition i)⁻¹ = transposition i := inv_eq_of_mul_eq_one_right (transposition_mul_self i)

private theorem transposition_apply_of_dist {m : ℕ} {i j : Fin (m - 1)}
    (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    transposition i (strand j) = strand j ∧ transposition i (strandSucc j) = strandSucc j := by
  have hn := nodup_strand_strandSucc_strand_strandSucc (by omega : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  rw [transposition_eq_swap]
  exact ⟨Equiv.swap_apply_of_ne_of_ne (Ne.symm hn.1.2.1) (Ne.symm hn.2.1.1),
    Equiv.swap_apply_of_ne_of_ne (Ne.symm hn.1.2.2) (Ne.symm hn.2.1.2)⟩

private theorem braid3_transposition {m : ℕ} {i j : Fin (m - 1)} (hij : j.1 = i.1 + 1) :
    strand j = strandSucc i ∧ transposition i (strandSucc j) = strandSucc j ∧
    transposition j (strand i) = strand i ∧ transposition j (strandSucc i) = strandSucc j ∧
    transposition j (strandSucc j) = strandSucc i ∧
    transposition i * transposition j * transposition i =
      transposition j * transposition i * transposition j := by
  have hsj : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij.symm
  refine ⟨hsj, ?_, ?_, by rw [← hsj, transposition_apply_strand],
    by rw [← hsj, transposition_apply_strandSucc], transposition_braid (Or.inl hij.symm)⟩
  · rw [transposition_eq_swap]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm (strand_ne_strandSucc_of_succ hij.symm))
      (Ne.symm (strandSucc_ne_strandSucc (fun h ↦ by omega)))
  · rw [transposition_eq_swap, hsj]
    exact Equiv.swap_apply_of_ne_of_ne (strand_ne_strandSucc i)
      (strand_ne_strandSucc_of_succ hij.symm)

section EllDemazure
variable {K : Type*} [Field K]

/-- Elliptic Demazure operator $\mathcal{C}_i^\nu$ in additive coordinates. -/
def ellDemazure (θ : K → K) {m : ℕ} (h : K) (i : Fin (m - 1)) (ν : K)
    (f : (Fin m → K) → K) : (Fin m → K) → K :=
  fun x ↦ ellDelta θ (x (strandSucc i) - x (strand i)) ν * f x +
    ellDelta θ (x (strand i) - x (strandSucc i)) h * permAct (transposition i) f x
theorem ellDemazure_def (θ : K → K) {m : ℕ} (h : K) (i : Fin (m - 1)) (ν : K)
    (f : (Fin m → K) → K) (x : Fin m → K) :
    ellDemazure θ h i ν f x = ellDelta θ (x (strandSucc i) - x (strand i)) ν * f x +
      ellDelta θ (x (strand i) - x (strandSucc i)) h * f (x ∘ transposition i) := by rfl
theorem ellDemazure_add (θ : K → K) {m : ℕ} (h : K) (i : Fin (m - 1)) (ν : K)
    (f g : (Fin m → K) → K) (x : Fin m → K) :
    ellDemazure θ h i ν (fun y ↦ f y + g y) x =
      ellDemazure θ h i ν f x + ellDemazure θ h i ν g x := by simp only [ellDemazure_def]; ring
theorem ellDemazure_const_mul (θ : K → K) {m : ℕ} (h : K) (i : Fin (m - 1)) (ν c : K)
    (f : (Fin m → K) → K) (x : Fin m → K) :
    ellDemazure θ h i ν (fun y ↦ c * f y) x = c * ellDemazure θ h i ν f x := by
  simp only [ellDemazure_def]; ring

/-- Normalized elliptic Demazure operator $\overline{\mathcal{C}}_i^\nu =
\delta_\theta(\nu, h)^{-1}\,\mathcal{C}_i^\nu$. -/
def ellDemazureBar (θ : K → K) {m : ℕ} (h : K) (i : Fin (m - 1)) (ν : K)
    (f : (Fin m → K) → K) : (Fin m → K) → K :=
  fun x ↦ (ellDelta θ ν h)⁻¹ * ellDemazure θ h i ν f x
theorem ellDemazureBar_def (θ : K → K) {m : ℕ} (h : K) (i : Fin (m - 1)) (ν : K)
    (f : (Fin m → K) → K) (x : Fin m → K) :
    ellDemazureBar θ h i ν f x = (ellDelta θ ν h)⁻¹ * ellDemazure θ h i ν f x := by rfl
private theorem ellDemazureBar_eq_fun (θ : K → K) {m : ℕ} (h : K) (i : Fin (m - 1)) (ν : K)
    (f : (Fin m → K) → K) :
    ellDemazureBar θ h i ν f = fun x ↦ (ellDelta θ ν h)⁻¹ * ellDemazure θ h i ν f x := by rfl

/-- Distant commutation of $\mathcal{C}_i^\mu$ and $\mathcal{C}_j^\nu$ when $|i - j| > 1$. -/
theorem ellDemazure_comm_of_dist (θ : K → K) {m : ℕ} (h : K) {i j : Fin (m - 1)}
    (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) (μ ν : K) (f : (Fin m → K) → K) :
    ellDemazure θ h i μ (ellDemazure θ h j ν f) =
      ellDemazure θ h j ν (ellDemazure θ h i μ f) := by
  funext x; obtain ⟨hi1, hi2⟩ := transposition_apply_of_dist hij
  obtain ⟨hj1, hj2⟩ := transposition_apply_of_dist hij.symm
  have hcomm : (x ∘ transposition i) ∘ transposition j =
      (x ∘ transposition j) ∘ transposition i := by
    change x ∘ (transposition i * transposition j) = x ∘ (transposition j * transposition i)
    rw [transposition_mul_transposition_comm (by omega)]
  simp only [ellDemazure_def, Function.comp_apply, hi1, hi2, hj1, hj2, hcomm]; ring

/-- Distant commutation of $\overline{\mathcal{C}}_i^\mu$ and $\overline{\mathcal{C}}_j^\nu$. -/
theorem ellDemazureBar_comm_of_dist (θ : K → K) {m : ℕ} (h : K) {i j : Fin (m - 1)}
    (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) (μ ν : K) (f : (Fin m → K) → K) :
    ellDemazureBar θ h i μ (ellDemazureBar θ h j ν f) =
      ellDemazureBar θ h j ν (ellDemazureBar θ h i μ f) := by
  funext x; simp only [ellDemazureBar_eq_fun, ellDemazure_const_mul]
  rw [ellDemazure_comm_of_dist θ h hij]; ring

section OddRiemannDemazure
variable {θ : K → K} [hθ : IsOddRiemannTheta θ]
private theorem comp_transposition_self {m : ℕ} {α : Type*} (x : Fin m → α) (i : Fin (m - 1)) :
    (x ∘ transposition i) ∘ transposition i = x := by
  change x ∘ (transposition i * transposition i) = x; rw [transposition_mul_self]; rfl

/-- **Twisted braid relation** (Theorem `identities`, first part). -/
theorem ellDemazure_braid {m : ℕ} {h : K} {i j : Fin (m - 1)} (hij : j.1 = i.1 + 1)
    {μ ν : K} (f : (Fin m → K) → K) (x : Fin m → K)
    (h01 : θ (x (strandSucc i) - x (strand i)) ≠ 0)
    (h12 : θ (x (strandSucc j) - x (strandSucc i)) ≠ 0)
    (h02 : θ (x (strandSucc j) - x (strand i)) ≠ 0)
    (hh : θ h ≠ 0) (hμ : θ μ ≠ 0) (hν : θ ν ≠ 0) (hμν : θ (μ + ν) ≠ 0) :
    ellDemazure θ h i ν (ellDemazure θ h j (μ + ν) (ellDemazure θ h i μ f)) x =
      ellDemazure θ h j μ (ellDemazure θ h i (μ + ν) (ellDemazure θ h j ν f)) x := by
  obtain ⟨hsj, hsi_i2, hsj_i0, hsj_i1, hsj_i2, hbraid⟩ := braid3_transposition hij
  set a := x (strandSucc i) - x (strand i); set b := x (strandSucc j) - x (strandSucc i)
  have hab : a + b = x (strandSucc j) - x (strand i) := by ring
  have h4 := ellDelta_braid_four_term (θ := θ) h01 h12 (by rwa [hab]) hμ hν hμν hh
  have hb1 := ellDelta_blowup (θ := θ) h01 h12 (by rwa [hab]) hν hμν
    (by rw [show ν - (μ + ν) = -μ by ring, hθ.neg]; exact neg_ne_zero.mpr hμ)
  have hb2 := ellDelta_blowup (θ := θ) h12 h01 (by rw [add_comm]; rwa [hab]) hμ hμν
    (by rw [show μ - (μ + ν) = -ν by ring, hθ.neg]; exact neg_ne_zero.mpr hν)
  rw [show μ + ν - ν = μ by ring, show ν - (μ + ν) = -μ by ring] at hb1
  rw [add_comm b a, show μ + ν - μ = ν by ring, show μ - (μ + ν) = -ν by ring] at hb2
  simp only [ellDemazure_def, Function.comp_apply, hsj, transposition_apply_strand,
    transposition_apply_strandSucc, hsi_i2, hsj_i0, hsj_i1, hsj_i2, comp_transposition_self,
    show ((x ∘ transposition i) ∘ transposition j) ∘ transposition i =
        ((x ∘ transposition j) ∘ transposition i) ∘ transposition j by
      change x ∘ (transposition i * transposition j * transposition i) =
        x ∘ (transposition j * transposition i * transposition j); rw [hbraid],
    ← hab, show x (strand i) - x (strandSucc i) = -a by ring,
    show x (strandSucc i) - x (strandSucc j) = -b by ring,
    show x (strand i) - x (strandSucc j) = -(a + b) by ring]
  linear_combination f x * h4 + ellDelta θ (-a) h * f (x ∘ transposition i) *
      (hb1 + ellDelta θ (a + b) (μ + ν) * ellDelta_neg_add_self (θ := θ) a μ) -
    ellDelta θ (-b) h * f (x ∘ transposition j) *
      (hb2 + ellDelta θ (a + b) (μ + ν) * ellDelta_neg_add_self (θ := θ) b ν)

/-- **Quadratic relation** (Theorem `identities`, second part). -/
theorem ellDemazure_quad {m : ℕ} {h : K} (i : Fin (m - 1)) {μ : K}
    (f : (Fin m → K) → K) (x : Fin m → K)
    (hx : θ (x (strandSucc i) - x (strand i)) ≠ 0) (hh : θ h ≠ 0) (hμ : θ μ ≠ 0) :
    ellDemazure θ h i μ (ellDemazure θ h i (-μ) f) x =
      ellDelta θ h μ * ellDelta θ h (-μ) * f x := by
  set a := x (strandSucc i) - x (strand i)
  have hq := ellDelta_quadratic_scalar (θ := θ) hx hh hμ
  rw [ellDelta_comm θ (-μ) h, ellDelta_comm θ μ h] at hq
  simp only [ellDemazure_def, Function.comp_apply, transposition_apply_strand,
    transposition_apply_strandSucc, show x (strand i) - x (strandSucc i) = -a by ring,
    comp_transposition_self]
  linear_combination f x * hq +
    ellDelta θ (-a) h * f (x ∘ transposition i) * ellDelta_neg (θ := θ) a μ

/-- Normalized quadratic relation $\overline{\mathcal{C}}_i^\mu \overline{\mathcal{C}}_i^{-\mu}
= \mathrm{id}$. -/
theorem ellDemazureBar_quad {m : ℕ} {h : K} (i : Fin (m - 1)) {μ : K}
    (f : (Fin m → K) → K) (x : Fin m → K)
    (hx : θ (x (strandSucc i) - x (strand i)) ≠ 0) (hh : θ h ≠ 0) (hμ : θ μ ≠ 0)
    (hμh : θ (μ + h) ≠ 0) (hnμh : θ (-μ + h) ≠ 0) :
    ellDemazureBar θ h i μ (ellDemazureBar θ h i (-μ) f) x = f x := by
  have hd1 : ellDelta θ μ h ≠ 0 := by rw [ellDelta_def]; exact div_ne_zero hμh (mul_ne_zero hμ hh)
  have hd2 : ellDelta θ (-μ) h ≠ 0 := by
    rw [ellDelta_def]
    exact div_ne_zero hnμh (mul_ne_zero (by rw [hθ.neg]; exact neg_ne_zero.mpr hμ) hh)
  simp only [ellDemazureBar_eq_fun, ellDemazure_const_mul]
  rw [ellDemazure_quad i f x hx hh hμ, ellDelta_comm θ h μ, ellDelta_comm θ h (-μ)]
  field_simp [hd1, hd2]

/-- Normalized twisted braid relation for $\overline{\mathcal{C}}_i^\nu$. -/
theorem ellDemazureBar_braid {m : ℕ} {h : K} {i j : Fin (m - 1)} (hij : j.1 = i.1 + 1)
    {μ ν : K} (f : (Fin m → K) → K) (x : Fin m → K)
    (h01 : θ (x (strandSucc i) - x (strand i)) ≠ 0)
    (h12 : θ (x (strandSucc j) - x (strandSucc i)) ≠ 0)
    (h02 : θ (x (strandSucc j) - x (strand i)) ≠ 0)
    (hh : θ h ≠ 0) (hμ : θ μ ≠ 0) (hν : θ ν ≠ 0) (hμν : θ (μ + ν) ≠ 0) :
    ellDemazureBar θ h i ν (ellDemazureBar θ h j (μ + ν) (ellDemazureBar θ h i μ f)) x =
      ellDemazureBar θ h j μ (ellDemazureBar θ h i (μ + ν) (ellDemazureBar θ h j ν f)) x := by
  simp only [ellDemazureBar_eq_fun, ellDemazure_const_mul]
  rw [ellDemazure_braid hij f x h01 h12 h02 hh hμ hν hμν]; ring

/-- Weyl-group Demazure operator $\mathcal{C}_i^{\mu_{i+1} - \mu_i} \circ s_i^\mu$ (Section 9). -/
def weylDemazure (θ : K → K) {n : ℕ} (h : K) (i : Fin (n - 1))
    (f : (Fin n → K) → (Fin n → K) → K) : (Fin n → K) → (Fin n → K) → K :=
  fun γ μ ↦ ellDemazure θ h i (μ (strandSucc i) - μ (strand i))
    (fun γ' ↦ f γ' (μ ∘ transposition i)) γ
theorem weylDemazure_def (θ : K → K) {n : ℕ} (h : K) (i : Fin (n - 1))
    (f : (Fin n → K) → (Fin n → K) → K) (γ μ : Fin n → K) :
    weylDemazure θ h i f γ μ = ellDemazure θ h i (μ (strandSucc i) - μ (strand i))
      (fun γ' ↦ f γ' (μ ∘ transposition i)) γ := by rfl
/-- Quadratic relation for `weylDemazure`. -/
theorem weylDemazure_quad {n : ℕ} {h : K} (i : Fin (n - 1))
    (f : (Fin n → K) → (Fin n → K) → K) (γ μ : Fin n → K)
    (hγ : θ (γ (strandSucc i) - γ (strand i)) ≠ 0) (hh : θ h ≠ 0)
    (hμ : θ (μ (strandSucc i) - μ (strand i)) ≠ 0) :
    weylDemazure θ h i (weylDemazure θ h i f) γ μ =
      ellDelta θ h (μ (strandSucc i) - μ (strand i)) *
        ellDelta θ h (-(μ (strandSucc i) - μ (strand i))) * f γ μ := by
  simp only [weylDemazure_def, Function.comp_apply, transposition_apply_strand,
    transposition_apply_strandSucc, comp_transposition_self,
    show μ (strand i) - μ (strandSucc i) = -(μ (strandSucc i) - μ (strand i)) by ring]
  exact ellDemazure_quad i (fun γ' ↦ f γ' μ) γ hγ hh hμ

/-- Normalized Weyl-group Demazure operator $\overline{\mathcal{C}}_i^{\mu_{i+1}-\mu_i} \circ
s_i^\mu$. -/
def weylDemazureBar (θ : K → K) {n : ℕ} (h : K) (i : Fin (n - 1))
    (f : (Fin n → K) → (Fin n → K) → K) : (Fin n → K) → (Fin n → K) → K :=
  fun γ μ ↦ ellDemazureBar θ h i (μ (strandSucc i) - μ (strand i))
    (fun γ' ↦ f γ' (μ ∘ transposition i)) γ
theorem weylDemazureBar_def (θ : K → K) {n : ℕ} (h : K) (i : Fin (n - 1))
    (f : (Fin n → K) → (Fin n → K) → K) (γ μ : Fin n → K) :
    weylDemazureBar θ h i f γ μ = ellDemazureBar θ h i (μ (strandSucc i) - μ (strand i))
      (fun γ' ↦ f γ' (μ ∘ transposition i)) γ := by rfl
/-- Involution relation for `weylDemazureBar`. -/
theorem weylDemazureBar_quad {n : ℕ} {h : K} (i : Fin (n - 1))
    (f : (Fin n → K) → (Fin n → K) → K) (γ μ : Fin n → K)
    (hγ : θ (γ (strandSucc i) - γ (strand i)) ≠ 0) (hh : θ h ≠ 0)
    (hμ : θ (μ (strandSucc i) - μ (strand i)) ≠ 0)
    (hμh : θ (μ (strandSucc i) - μ (strand i) + h) ≠ 0)
    (hnμh : θ (-(μ (strandSucc i) - μ (strand i)) + h) ≠ 0) :
    weylDemazureBar θ h i (weylDemazureBar θ h i f) γ μ = f γ μ := by
  simp only [weylDemazureBar_def, Function.comp_apply, transposition_apply_strand,
    transposition_apply_strandSucc, comp_transposition_self,
    show μ (strand i) - μ (strandSucc i) = -(μ (strandSucc i) - μ (strand i)) by ring]
  exact ellDemazureBar_quad i (fun γ' ↦ f γ' μ) γ hγ hh hμ hμh hnμh
/-- Braid relation for `weylDemazureBar`. -/
theorem weylDemazureBar_braid {n : ℕ} {h : K} {i j : Fin (n - 1)} (hij : j.1 = i.1 + 1)
    (f : (Fin n → K) → (Fin n → K) → K) (γ μ : Fin n → K)
    (hγ01 : θ (γ (strandSucc i) - γ (strand i)) ≠ 0)
    (hγ12 : θ (γ (strandSucc j) - γ (strandSucc i)) ≠ 0)
    (hγ02 : θ (γ (strandSucc j) - γ (strand i)) ≠ 0) (hh : θ h ≠ 0)
    (hμ01 : θ (μ (strandSucc i) - μ (strand i)) ≠ 0)
    (hμ12 : θ (μ (strandSucc j) - μ (strandSucc i)) ≠ 0)
    (hμ02 : θ (μ (strandSucc j) - μ (strand i)) ≠ 0) :
    weylDemazureBar θ h i (weylDemazureBar θ h j (weylDemazureBar θ h i f)) γ μ =
      weylDemazureBar θ h j (weylDemazureBar θ h i (weylDemazureBar θ h j f)) γ μ := by
  obtain ⟨hsj, hsi_i2, hsj_i0, hsj_i1, hsj_i2, hbraid⟩ := braid3_transposition hij
  simp only [weylDemazureBar_def, Function.comp_apply, hsj, transposition_apply_strand,
    transposition_apply_strandSucc, hsi_i2, hsj_i0, hsj_i1, hsj_i2,
    show ((μ ∘ transposition i) ∘ transposition j) ∘ transposition i =
        ((μ ∘ transposition j) ∘ transposition i) ∘ transposition j by
      change μ ∘ (transposition i * transposition j * transposition i) =
        μ ∘ (transposition j * transposition i * transposition j); rw [hbraid]]
  have hsum : μ (strandSucc j) - μ (strand i) =
      (μ (strandSucc j) - μ (strandSucc i)) + (μ (strandSucc i) - μ (strand i)) := by ring
  rw [hsum]; exact ellDemazureBar_braid hij _ γ hγ01 hγ12 hγ02 hh hμ12 hμ01 (by rwa [← hsum])
end OddRiemannDemazure
end EllDemazure

/-- Counterexample to the parameter-order typo in the introductory braid display (Section 9,
Equation `(11)`): evaluated on the entire holomorphic polynomial
`f(y) = (125 / 2) (y₀ - 1/5) (y₀ - 2/5) (y₁ - 1/5)` on `ℂ^3`. -/
theorem paper_ellbraid_eq_false :
    let θ := normTheta UpperHalfPlane.I
    let x : Fin 3 → ℂ := ![(0 : ℂ), 1 / 5, 2 / 5]
    let i₀ : Fin (3 - 1) := ⟨0, by omega⟩
    let i₁ : Fin (3 - 1) := ⟨1, by omega⟩
    let f : (Fin 3 → ℂ) → ℂ := fun y ↦ (125 / 2 : ℂ) * (y 0 - 1 / 5) * (y 0 - 2 / 5) * (y 1 - 1 / 5)
    (∀ a b : Fin 3, a ≠ b → θ (x a - x b) ≠ 0) ∧
      θ (1 / 7) ≠ 0 ∧ θ (1 / 5) ≠ 0 ∧ θ (2 / 5) ≠ 0 ∧ θ ((1 / 5 : ℂ) - 2 / 5) ≠ 0 ∧
      ellDemazure θ (1 / 7) i₀ (1 / 5)
          (ellDemazure θ (1 / 7) i₁ ((1 / 5 : ℂ) - 2 / 5)
            (ellDemazure θ (1 / 7) i₀ (2 / 5) f)) x ≠
        ellDemazure θ (1 / 7) i₁ (2 / 5)
          (ellDemazure θ (1 / 7) i₀ ((1 / 5 : ℂ) - 2 / 5)
            (ellDemazure θ (1 / 7) i₁ (1 / 5) f)) x := by
  intro θ x i₀ i₁ f
  have : IsOddRiemannTheta θ := isOddRiemannTheta_normTheta UpperHalfPlane.I
  have hxne : ∀ a b : Fin 3, a ≠ b → θ (x a - x b) ≠ 0 := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
      exact normTheta_real_ne_zero _ (by simp [x]) (by norm_num [x]) (by norm_num [x])
  refine ⟨hxne, normTheta_real_ne_zero _ (by simp) (by norm_num) (by norm_num),
    normTheta_real_ne_zero _ (by simp) (by norm_num) (by norm_num),
    normTheta_real_ne_zero _ (by simp) (by norm_num) (by norm_num),
    normTheta_real_ne_zero _ (by simp) (by norm_num) (by norm_num), ?_⟩
  have hs0 : strand i₀ = (0 : Fin 3) := Fin.ext (val_strand i₀)
  have hs0' : strandSucc i₀ = (1 : Fin 3) := Fin.ext (val_strandSucc i₀)
  have hs1 : strand i₁ = (1 : Fin 3) := Fin.ext (val_strand i₁)
  have hs1' : strandSucc i₁ = (2 : Fin 3) := Fin.ext (val_strandSucc i₁)
  have ht0 : transposition i₀ = Equiv.swap (0 : Fin 3) 1 := by rw [transposition_eq_swap, hs0, hs0']
  have ht1 : transposition i₁ = Equiv.swap (1 : Fin 3) 2 := by rw [transposition_eq_swap, hs1, hs1']
  have hf_eq (w : Equiv.Perm (Fin 3)) : f (x ∘ w) = if w = Equiv.swap 1 2 then 1 else 0 := by
    have hc : w = 1 ∨ w = Equiv.swap 0 1 ∨ w = Equiv.swap 1 2 ∨ w = Equiv.swap 0 2 ∨
        w = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ w = Equiv.swap 1 2 * Equiv.swap 0 1 := by
      revert w; decide
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (split_ifs with h <;> first | exact absurd h (by decide) |
        norm_num [f, Equiv.swap_apply_def, x])
  have hfx : f x = 0 := by simp [f, x]
  have hcomp : ∀ u v : Equiv.Perm (Fin 3), (x ∘ u) ∘ v = x ∘ (u * v) := fun _ _ ↦ rfl
  have hne1 : ¬Equiv.swap (0 : Fin 3) 1 = Equiv.swap 1 2 := by decide
  have hne2 : ¬Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 1 2 := by decide
  have hne3 : ¬Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 = Equiv.swap 1 2 := by decide
  have hlhs : ellDemazure θ (1 / 7) i₀ (1 / 5)
      (ellDemazure θ (1 / 7) i₁ ((1 / 5 : ℂ) - 2 / 5) (ellDemazure θ (1 / 7) i₀ (2 / 5) f)) x =
      ellDelta θ (1 / 5) (1 / 5) * ellDelta θ (-(1 / 5 : ℂ)) (1 / 7) *
        ellDelta θ (2 / 5) (2 / 5) := by
    simp only [ellDemazure_def, hs0, hs0', hs1, hs1', ht0, ht1, hcomp, hfx, hf_eq,
      Function.comp_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def, hne1, hne2, hne3,
      show ¬Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 1 = Equiv.swap 1 2 by decide,
      show ¬Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * Equiv.swap 0 1 = Equiv.swap 1 2 by decide,
      ↓reduceIte, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num; ring
  have hrhs : ellDemazure θ (1 / 7) i₁ (2 / 5)
      (ellDemazure θ (1 / 7) i₀ ((1 / 5 : ℂ) - 2 / 5) (ellDemazure θ (1 / 7) i₁ (1 / 5) f)) x =
      0 := by
    simp only [ellDemazure_def, hs0, hs0', hs1, hs1', ht0, ht1, hcomp, hfx, hf_eq,
      Function.comp_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def, hne1, hne2, hne3,
      show ¬Equiv.swap (1 : Fin 3) 2 * Equiv.swap 1 2 = Equiv.swap 1 2 by decide,
      show ¬Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * Equiv.swap 1 2 = Equiv.swap 1 2 by decide,
      ↓reduceIte, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  rw [hlhs, hrhs]
  have hd : ∀ a b : ℂ, θ (a + b) ≠ 0 → θ a ≠ 0 → θ b ≠ 0 → ellDelta θ a b ≠ 0 :=
    fun a b h1 h2 h3 ↦ by rw [ellDelta_def]; exact div_ne_zero h1 (mul_ne_zero h2 h3)
  refine mul_ne_zero (mul_ne_zero (hd _ _ ?_ ?_ ?_) (hd _ _ ?_ ?_ ?_)) (hd _ _ ?_ ?_ ?_) <;>
    exact normTheta_real_ne_zero _ (by simp) (by norm_num) (by norm_num)

/-! ### 2. Purity, line-bundle types, and Lemma `wzor_na_nu` (Section 12) -/

section Purity
variable {n m p : ℕ}

/-- A function $f : \mathbb{C}^n \to \mathbb{C}$ is *pure of type $A$* if it transforms under
$\mathbb{Z}^n \oplus \mathbb{Z}^n$ by `lineBundleFactor τ A`. -/
def IsPureOfType (τ : UpperHalfPlane) (A : Matrix (Fin n) (Fin n) ℤ) (f : (Fin n → ℂ) → ℂ) :
    Prop :=
  ∀ k l : Fin n → ℤ, ∀ z : Fin n → ℂ,
    f (fun j ↦ z j + (k j : ℂ) + (l j : ℂ) * (τ : ℂ)) = lineBundleFactor τ A k l z * f z
theorem isPureOfType_def (τ : UpperHalfPlane) (A : Matrix (Fin n) (Fin n) ℤ)
    (f : (Fin n → ℂ) → ℂ) :
    IsPureOfType τ A f ↔ ∀ k l : Fin n → ℤ, ∀ z : Fin n → ℂ,
      f (fun j ↦ z j + (k j : ℂ) + (l j : ℂ) * (τ : ℂ)) =
        lineBundleFactor τ A k l z * f z := Iff.rfl

theorem lineBundleFactor_neg (τ : UpperHalfPlane) (A : Matrix (Fin n) (Fin n) ℤ)
    (k l : Fin n → ℤ) (z : Fin n → ℂ) :
    lineBundleFactor τ (-A) k l z = (lineBundleFactor τ A k l z)⁻¹ := by
  simp only [lineBundleFactor_def, Matrix.neg_apply, Int.cast_neg, mul_neg, neg_mul,
    Finset.sum_neg_distrib, zpow_neg, Complex.exp_neg, mul_inv_rev]; ring
theorem lineBundleFactor_ne_zero (τ : UpperHalfPlane) (A : Matrix (Fin n) (Fin n) ℤ)
    (k l : Fin n → ℤ) (z : Fin n → ℂ) : lineBundleFactor τ A k l z ≠ 0 := by
  rw [lineBundleFactor_def]
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num))
    (zpow_ne_zero _ (neg_ne_zero.mpr (Complex.exp_ne_zero _)))) (Complex.exp_ne_zero _)

theorem IsPureOfType.mul {τ : UpperHalfPlane} {A B : Matrix (Fin n) (Fin n) ℤ}
    {f g : (Fin n → ℂ) → ℂ} (hf : IsPureOfType τ A f) (hg : IsPureOfType τ B g) :
    IsPureOfType τ (A + B) (fun z ↦ f z * g z) :=
  fun k l z ↦ section_mul_lineBundle_transform τ hf hg k l z
theorem IsPureOfType.inv {τ : UpperHalfPlane} {A : Matrix (Fin n) (Fin n) ℤ}
    {f : (Fin n → ℂ) → ℂ} (hf : IsPureOfType τ A f) :
    IsPureOfType τ (-A) (fun z ↦ (f z)⁻¹) := fun k l z ↦ by
  dsimp only; rw [hf k l z, mul_inv, lineBundleFactor_neg]
theorem IsPureOfType.add {τ : UpperHalfPlane} {A : Matrix (Fin n) (Fin n) ℤ}
    {f g : (Fin n → ℂ) → ℂ} (hf : IsPureOfType τ A f) (hg : IsPureOfType τ A g) :
    IsPureOfType τ A (fun z ↦ f z + g z) := fun k l z ↦ by
  dsimp only; rw [hf k l z, hg k l z, mul_add]

private theorem norm_lineBundleFactor_scale (τ : UpperHalfPlane) (A : Matrix (Fin n) (Fin n) ℤ)
    (u : Fin n → ℤ) (z : Fin n → ℂ) (t : ℤ) :
    ‖lineBundleFactor τ A 0 (fun i ↦ t * u i) z‖ =
      Real.exp (π * τ.im * ((∑ i, ∑ j, u i * A i j * u j : ℤ) : ℝ) * (t : ℝ) ^ 2 +
        2 * π * (∑ i, ∑ j, (u i : ℂ) * (A i j : ℂ) * z j).im * (t : ℝ)) := by
  rw [lineBundleFactor_def, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    norm_zpow, norm_neg, Complex.norm_exp, Complex.norm_exp, ← Real.rpow_intCast, ← Real.exp_mul,
    ← Real.exp_add]; congr 1
  have hq : (∑ i, ∑ j, (t * u i) * A i j * (t * u j)) = t ^ 2 * ∑ i, ∑ j, u i * A i j * u j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hl : (∑ i, ∑ j, ((t * u i : ℤ) : ℂ) * (A i j : ℂ) * z j).im =
      (t : ℝ) * (∑ i, ∑ j, (u i : ℂ) * (A i j : ℂ) * z j).im := by
    rw [show (∑ i, ∑ j, ((t * u i : ℤ) : ℂ) * (A i j : ℂ) * z j) =
        ((t : ℝ) : ℂ) * ∑ i, ∑ j, (u i : ℂ) * (A i j : ℂ) * z j by
      simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by push_cast; ring, Complex.im_ofReal_mul]
  rw [hq, show (-(π : ℂ) * I * (τ : ℂ)).re = π * τ.im by simp [Complex.mul_re, Complex.mul_im],
    show (-2 * (π : ℂ) * I * ∑ i, ∑ j, ((t * u i : ℤ) : ℂ) * (A i j : ℂ) * z j).re =
      2 * π * (∑ i, ∑ j, ((t * u i : ℤ) : ℂ) * (A i j : ℂ) * z j).im by
      simp [Complex.mul_re, Complex.mul_im], hl]; push_cast; ring

private theorem symm_eq_of_quad_eq {A₁ A₂ : Matrix (Fin n) (Fin n) ℤ}
    (h1 : A₁.IsSymm) (h2 : A₂.IsSymm)
    (hq : ∀ u : Fin n → ℤ, (∑ i, ∑ j, u i * A₁ i j * u j) = ∑ i, ∑ j, u i * A₂ i j * u j) :
    A₁ = A₂ := by
  have hdiag : ∀ a, A₁ a a = A₂ a a := fun a ↦ by simpa [Pi.single_apply] using hq (Pi.single a 1)
  ext a b; by_cases hab : a = b
  · subst hab; exact hdiag a
  · have h := hq (Pi.single a 1 + Pi.single b 1)
    simp only [Pi.add_apply, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h
    have hs1 : A₁ b a = A₁ a b := congrFun (congrFun h1 a) b
    have hs2 : A₂ b a = A₂ a b := congrFun (congrFun h2 a) b
    linarith [hdiag a, hdiag b]

/-- Distinct symmetric integer matrices yield distinct `lineBundleFactor` cocycles at each $z_0$. -/
theorem eq_of_lineBundleFactor_eq (τ : UpperHalfPlane) {A₁ A₂ : Matrix (Fin n) (Fin n) ℤ}
    (h1 : A₁.IsSymm) (h2 : A₂.IsSymm)
    (heq : ∃ z₀, ∀ l, lineBundleFactor τ A₁ 0 l z₀ = lineBundleFactor τ A₂ 0 l z₀) :
    A₁ = A₂ := by
  rcases heq with ⟨z₀, hz₀⟩
  refine symm_eq_of_quad_eq h1 h2 fun u ↦ ?_
  have hsc : ∀ t : ℤ,
      π * τ.im * ((∑ i, ∑ j, u i * A₁ i j * u j : ℤ) : ℝ) * (t : ℝ) ^ 2 +
          2 * π * (∑ i, ∑ j, (u i : ℂ) * (A₁ i j : ℂ) * z₀ j).im * (t : ℝ) =
        π * τ.im * ((∑ i, ∑ j, u i * A₂ i j * u j : ℤ) : ℝ) * (t : ℝ) ^ 2 +
          2 * π * (∑ i, ∑ j, (u i : ℂ) * (A₂ i j : ℂ) * z₀ j).im * (t : ℝ) := fun t ↦
    Real.exp_injective (by rw [← norm_lineBundleFactor_scale, ← norm_lineBundleFactor_scale, hz₀])
  have hpos := hsc 1; have hneg := hsc (-1)
  simp only [Int.cast_one, Int.cast_neg, one_pow, neg_sq, mul_one, mul_neg] at hpos hneg
  have hpi : 0 < π * τ.im := mul_pos Real.pi_pos τ.im_pos
  exact_mod_cast (by nlinarith : ((∑ i, ∑ j, u i * A₁ i j * u j : ℤ) : ℝ) =
    ((∑ i, ∑ j, u i * A₂ i j * u j : ℤ) : ℝ))

private theorem quad_roots_le_two {a b c : ℤ} (h : a ≠ 0 ∨ c ≠ 0) (S : Finset ℤ) :
    (S.filter fun t ↦ a * t ^ 2 + b * t + c = 0).card ≤ 2 := by
  by_contra hgt; push Not at hgt
  obtain ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
  simp only [Finset.mem_filter] at ht₁ ht₂ ht₃
  have e12 : a * (t₁ + t₂) + b = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h12) (by linear_combination ht₁.2 - ht₂.2)
  have e13 : a * (t₁ + t₃) + b = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h13) (by linear_combination ht₁.2 - ht₃.2)
  have ha : a = 0 := mul_right_cancel₀ (sub_ne_zero.mpr h23) (by linear_combination e12 - e13)
  have hb : b = 0 := by subst ha; linarith
  exact h.elim (· ha) (· (by subst ha; subst hb; linarith [ht₁.2]))

private theorem exists_quad_ne {k : ℕ} (Ds : Fin k → Matrix (Fin n) (Fin n) ℤ)
    (hS : ∀ r, (Ds r).IsSymm) (hN : ∀ r, Ds r ≠ 0) :
    ∃ u : Fin n → ℤ, ∀ r, (∑ i, ∑ j, u i * Ds r i j * u j) ≠ 0 := by
  let Q (D : Matrix (Fin n) (Fin n) ℤ) (u : Fin n → ℤ) : ℤ := ∑ i, ∑ j, u i * D i j * u j
  have hex : ∀ {D : Matrix (Fin n) (Fin n) ℤ}, D.IsSymm → D ≠ 0 → ∃ v, Q D v ≠ 0 := fun hD hne ↦ by
    by_contra hall; push Not at hall
    exact hne (symm_eq_of_quad_eq hD Matrix.isSymm_zero fun u ↦ by simpa [Q] using hall u)
  have hexp : ∀ {D : Matrix (Fin n) (Fin n) ℤ} (x y : Fin n → ℤ) (t : ℤ),
      Q D (fun i ↦ t * x i + y i) =
        Q D x * t ^ 2 + (∑ i, ∑ j, (x i * D i j * y j + y i * D i j * x j)) * t + Q D y := by
    intro D x y t; simp only [Q, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  induction k with
  | zero => exact ⟨0, fun r ↦ Fin.elim0 r⟩
  | succ k ih =>
      obtain ⟨w, hw⟩ := ih (fun r ↦ Ds r.castSucc) (fun r ↦ hS _) (fun r ↦ hN _)
      obtain ⟨v, hv⟩ := hex (hS (Fin.last k)) (hN (Fin.last k))
      let S : Finset ℤ := Finset.Icc 0 (2 * (k + 1) : ℤ)
      let B : Fin (k + 1) → Finset ℤ :=
        fun r ↦ S.filter fun t ↦ Q (Ds r) (fun i ↦ t * w i + v i) = 0
      have hbc : ∀ r, (B r).card ≤ 2 := fun r ↦ Fin.lastCases
        (by simpa only [B, hexp] using quad_roots_le_two (Or.inr hv) S)
        (fun r' ↦ by simpa only [B, hexp] using quad_roots_le_two (Or.inl (hw r')) S) r
      have hlt : (Finset.univ.biUnion B).card < S.card := by
        have h1 := Finset.card_biUnion_le (s := Finset.univ) (t := B)
        have h2 : ∑ r : Fin (k + 1), (B r).card ≤ 2 * (k + 1) := by
          simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) fun r _ ↦ hbc r
        have h3 : S.card = 2 * (k + 1) + 1 := by simp [S]; omega
        omega
      obtain ⟨t, htS, htU⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists, B, Finset.mem_filter,
        not_and] at htU
      exact ⟨fun i ↦ t * w i + v i, fun r ↦ htU r htS⟩

private theorem three_exp_absurd {d₁ d₂ d₃ : ℤ} {β₁ β₂ β₃ κ : ℝ} {c₁ c₂ c₃ : ℂ}
    (hκ : 0 < κ) (h12 : d₂ < d₁) (h13 : d₃ < d₁) (hc₁ : c₁ ≠ 0)
    (h : ∀ t : ℕ, ‖c₁‖ * Real.exp (κ * (d₁ : ℝ) * (t : ℝ) ^ 2 + β₁ * (t : ℝ)) ≤
      ‖c₂‖ * Real.exp (κ * (d₂ : ℝ) * (t : ℝ) ^ 2 + β₂ * (t : ℝ)) +
      ‖c₃‖ * Real.exp (κ * (d₃ : ℝ) * (t : ℝ) ^ 2 + β₃ * (t : ℝ))) : False := by
  have hc1pos : 0 < ‖c₁‖ := norm_pos_iff.mpr hc₁
  have hM : 0 < (‖c₂‖ + ‖c₃‖ + 1) / ‖c₁‖ := by positivity
  obtain ⟨t, ht⟩ := exists_nat_gt (max ((|β₂ - β₁| + |β₃ - β₁| + 1) / κ)
    (Real.log ((‖c₂‖ + ‖c₃‖ + 1) / ‖c₁‖)))
  have hκt : |β₂ - β₁| + |β₃ - β₁| + 1 < κ * (t : ℝ) := by
    rw [mul_comm]; exact (div_lt_iff₀ hκ).mp (lt_of_le_of_lt (le_max_left _ _) ht)
  have hexp_le : ∀ {d : ℤ} {β : ℝ}, d < d₁ → |β - β₁| + 1 ≤ κ * t →
      Real.exp (κ * (d : ℝ) * (t : ℝ) ^ 2 + β * (t : ℝ)) ≤
        Real.exp (-(t : ℝ)) * Real.exp (κ * (d₁ : ℝ) * (t : ℝ) ^ 2 + β₁ * (t : ℝ)) := by
    intro d β hd hβ; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have h1 : (d : ℝ) + 1 ≤ (d₁ : ℝ) := by exact_mod_cast (show d + 1 ≤ d₁ by omega)
    nlinarith [mul_le_mul_of_nonneg_right (show κ ≤ κ * ((d₁ : ℝ) - (d : ℝ)) by nlinarith)
      (sq_nonneg (t : ℝ)), Nat.cast_nonneg (α := ℝ) t, le_abs_self (β - β₁)]
  have he2 := hexp_le (β := β₂) h12 (by linarith [abs_nonneg (β₃ - β₁)])
  have he3 := hexp_le (β := β₃) h13 (by linarith [abs_nonneg (β₂ - β₁)])
  have hEpos : 0 < Real.exp (κ * (d₁ : ℝ) * (t : ℝ) ^ 2 + β₁ * (t : ℝ)) := Real.exp_pos _
  have hsmall : Real.exp (-(t : ℝ)) < ‖c₁‖ / (‖c₂‖ + ‖c₃‖ + 1) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact (Real.log_lt_iff_lt_exp hM).mp (lt_of_le_of_lt (le_max_right _ _) ht)
  have hstrict : (‖c₂‖ + ‖c₃‖) * Real.exp (-(t : ℝ)) < ‖c₁‖ := by
    have h1 := lt_of_le_of_lt (show (‖c₂‖ + ‖c₃‖) * Real.exp (-(t : ℝ)) ≤
        (‖c₂‖ + ‖c₃‖ + 1) * Real.exp (-(t : ℝ)) by nlinarith [Real.exp_pos (-(t : ℝ))])
      (mul_lt_mul_of_pos_left hsmall (by positivity : 0 < ‖c₂‖ + ‖c₃‖ + 1))
    rwa [mul_div_cancel₀ _ (by positivity)] at h1
  nlinarith [h t, norm_nonneg c₂, norm_nonneg c₃]

/-- Linear independence of distinct line-bundle types: if the sum of two nonzero pure functions
of symmetric types $A_1, A_2$ is pure of symmetric type $B$, then $A_1 = A_2$. -/
theorem eq_of_add_isPureOfType (τ : UpperHalfPlane) {A₁ A₂ B : Matrix (Fin n) (Fin n) ℤ}
    {g₁ g₂ : (Fin n → ℂ) → ℂ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm) (hB : B.IsSymm)
    (hg₁ : IsPureOfType τ A₁ g₁) (hg₂ : IsPureOfType τ A₂ g₂)
    (hsum : IsPureOfType τ B (fun z ↦ g₁ z + g₂ z))
    (hne₁ : ∃ z₁, g₁ z₁ ≠ 0) (hne₂ : ∃ z₂, g₂ z₂ ≠ 0) : A₁ = A₂ := by
  rcases hne₁ with ⟨z₁, hz₁⟩; rcases hne₂ with ⟨z₂, hz₂⟩
  have hrel0 : ∀ z l, lineBundleFactor τ A₁ 0 l z * g₁ z + lineBundleFactor τ A₂ 0 l z * g₂ z =
      lineBundleFactor τ B 0 l z * (g₁ z + g₂ z) := fun z l ↦ by
    have h := hsum 0 l z; dsimp only at h; rwa [hg₁ 0 l z, hg₂ 0 l z] at h
  by_cases h21 : g₂ z₁ = 0
  · have hBA₁ : B = A₁ := eq_of_lineBundleFactor_eq τ hB hA₁ ⟨z₁, fun l ↦ by
      have h := hrel0 z₁ l; rw [h21, mul_zero, add_zero, add_zero] at h
      exact mul_right_cancel₀ hz₁ h.symm⟩
    subst hBA₁; exact eq_of_lineBundleFactor_eq τ hA₁ hA₂ ⟨z₂, fun l ↦ by
      have h := hrel0 z₂ l; rw [mul_add] at h; exact mul_right_cancel₀ hz₂ (add_left_cancel h.symm)⟩
  by_cases hs0 : g₁ z₁ + g₂ z₁ = 0
  · refine eq_of_lineBundleFactor_eq τ hA₁ hA₂ ⟨z₁, fun l ↦ ?_⟩
    have h := hrel0 z₁ l; rw [hs0, mul_zero, eq_neg_of_add_eq_zero_right hs0, mul_neg] at h
    exact mul_right_cancel₀ hz₁ (sub_eq_zero.mp h)
  by_contra hne
  by_cases hBA₁ : B = A₁
  · subst hBA₁; exact hne (eq_of_lineBundleFactor_eq τ hA₁ hA₂ ⟨z₁, fun l ↦ by
      have h := hrel0 z₁ l; rw [mul_add] at h
      exact mul_right_cancel₀ h21 (add_left_cancel h.symm)⟩)
  by_cases hBA₂ : B = A₂
  · subst hBA₂; exact hne (eq_of_lineBundleFactor_eq τ hA₁ hA₂ ⟨z₁, fun l ↦ by
      have h := hrel0 z₁ l; rw [mul_add] at h; exact mul_right_cancel₀ hz₁ (add_right_cancel h)⟩)
  obtain ⟨u, hu⟩ := exists_quad_ne ![A₁ - A₂, A₁ - B, A₂ - B]
    (fun r ↦ by fin_cases r <;> [exact hA₁.sub hA₂; exact hA₁.sub hB; exact hA₂.sub hB])
    (fun r ↦ by fin_cases r <;> [exact sub_ne_zero.mpr hne;
      exact sub_ne_zero.mpr (Ne.symm hBA₁); exact sub_ne_zero.mpr (Ne.symm hBA₂)])
  let Q (M : Matrix (Fin n) (Fin n) ℤ) : ℤ := ∑ i, ∑ j, u i * M i j * u j
  have hsub : ∀ M₁ M₂ : Matrix (Fin n) (Fin n) ℤ,
      (∑ i, ∑ j, u i * (M₁ - M₂) i j * u j) = Q M₁ - Q M₂ := fun _ _ ↦ by
    simp only [Q, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have hd12 : Q A₁ ≠ Q A₂ := sub_ne_zero.mp (by rw [← hsub]; exact hu 0)
  have hd13 : Q A₁ ≠ Q B := sub_ne_zero.mp (by rw [← hsub]; exact hu 1)
  have hd23 : Q A₂ ≠ Q B := sub_ne_zero.mp (by rw [← hsub]; exact hu 2)
  have hdom : ∀ {M₁ M₂ M₃ : Matrix (Fin n) (Fin n) ℤ} {c₁ c₂ c₃ : ℂ},
      Q M₂ < Q M₁ → Q M₃ < Q M₁ → c₁ ≠ 0 →
      (∀ t : ℕ, c₁ * lineBundleFactor τ M₁ 0 (fun i ↦ (t : ℤ) * u i) z₁ =
        c₂ * lineBundleFactor τ M₂ 0 (fun i ↦ (t : ℤ) * u i) z₁ +
        c₃ * lineBundleFactor τ M₃ 0 (fun i ↦ (t : ℤ) * u i) z₁) → False := by
    intro M₁ M₂ M₃ c₁ c₂ c₃ h21 h31 hc₁ heq
    refine three_exp_absurd (β₁ := 2 * π * (∑ i, ∑ j, (u i : ℂ) * (M₁ i j : ℂ) * z₁ j).im)
      (β₂ := 2 * π * (∑ i, ∑ j, (u i : ℂ) * (M₂ i j : ℂ) * z₁ j).im)
      (β₃ := 2 * π * (∑ i, ∑ j, (u i : ℂ) * (M₃ i j : ℂ) * z₁ j).im)
      (c₂ := c₂) (c₃ := c₃) (mul_pos Real.pi_pos τ.im_pos) h21 h31 hc₁ fun t ↦ ?_
    simpa only [norm_mul, ← heq t, norm_lineBundleFactor_scale, Int.cast_natCast] using norm_add_le
      (c₂ * lineBundleFactor τ M₂ 0 (fun i ↦ (t : ℤ) * u i) z₁)
      (c₃ * lineBundleFactor τ M₃ 0 (fun i ↦ (t : ℤ) * u i) z₁)
  rcases lt_or_gt_of_ne hd12 with h12 | h21'
  · rcases lt_or_gt_of_ne hd23 with h23 | h32
    · exact hdom (c₂ := g₁ z₁) (c₃ := g₂ z₁) (lt_trans h12 h23) h23 hs0 fun t ↦ by
        linear_combination -(hrel0 z₁ (fun i ↦ (t : ℤ) * u i))
    · exact hdom (c₂ := -g₁ z₁) (c₃ := g₁ z₁ + g₂ z₁) h12 h32 h21 fun t ↦ by
        linear_combination hrel0 z₁ (fun i ↦ (t : ℤ) * u i)
  · rcases lt_or_gt_of_ne hd13 with h13 | h31
    · exact hdom (c₂ := g₁ z₁) (c₃ := g₂ z₁) h13 (lt_trans h21' h13) hs0 fun t ↦ by
        linear_combination -(hrel0 z₁ (fun i ↦ (t : ℤ) * u i))
    · exact hdom (c₂ := -g₂ z₁) (c₃ := g₁ z₁ + g₂ z₁) h21' h31 hz₁ fun t ↦ by
        linear_combination hrel0 z₁ (fun i ↦ (t : ℤ) * u i)

/-- Symmetric bilinear-pair matrix `(linPairMatrix u v) a b = u a * v b + v a * u b`. -/
def linPairMatrix (u v : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun a b ↦ u a * v b + v a * u b
@[simp] theorem linPairMatrix_apply (u v : Fin n → ℤ) (a b : Fin n) :
    linPairMatrix u v a b = u a * v b + v a * u b := by rfl
theorem linPairMatrix_isSymm (u v : Fin n → ℤ) : (linPairMatrix u v).IsSymm := by
  ext a b; simp [Matrix.transpose_apply]; ring
theorem linPairMatrix_add_left (u₁ u₂ v : Fin n → ℤ) :
    linPairMatrix (u₁ + u₂) v = linPairMatrix u₁ v + linPairMatrix u₂ v := by ext a b; simp; ring
@[simp] theorem linPairMatrix_zero_left (v : Fin n → ℤ) :
    linPairMatrix (0 : Fin n → ℤ) v = 0 := by ext a b; simp

/-- `ellF τ (u · z) (v · z)` is pure of type `linPairMatrix u v`. -/
theorem ellF_linear_isPureOfType (τ : UpperHalfPlane) (u v : Fin n → ℤ) :
    IsPureOfType τ (linPairMatrix u v)
      (fun z ↦ ellF τ (∑ a, (u a : ℂ) * z a) (∑ b, (v b : ℂ) * z b)) := fun k l z ↦ by
  dsimp only
  have hshift : ∀ w : Fin n → ℤ,
      (∑ a, (w a : ℂ) * (z a + (k a : ℂ) + (l a : ℂ) * (τ : ℂ))) =
        (∑ a, (w a : ℂ) * z a) + ((∑ a, w a * k a : ℤ) : ℂ) +
          ((∑ a, w a * l a : ℤ) : ℂ) * (τ : ℂ) := fun w ↦ by
    push_cast; simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  rw [hshift u, hshift v, ellF_add_int_mul_tau_add_int, lineBundleFactor_def]; congr 1
  have hmul : ∀ {R : Type} [CommRing R] (f g : Fin n → R),
      (∑ a, ∑ b, f a * g b) = (∑ a, f a) * (∑ b, g b) := fun f g ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum ..).symm
  have hq : ∀ c : Fin n → ℤ, (∑ a, ∑ b, c a * linPairMatrix u v a b * c b) =
      2 * ((∑ a, u a * c a) * (∑ b, v b * c b)) := fun c ↦ by
    simp only [linPairMatrix_apply, mul_add, add_mul, Finset.sum_add_distrib]
    rw [show (∑ a, ∑ b, c a * (u a * v b) * c b) = (∑ a, u a * c a) * (∑ b, v b * c b) by
        rw [← hmul]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring,
      show (∑ a, ∑ b, c a * (v a * u b) * c b) = (∑ a, u a * c a) * (∑ b, v b * c b) by
        rw [Finset.sum_comm, ← hmul]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring]; ring
  have hlz : (∑ a, ∑ b, (l a : ℂ) * ((linPairMatrix u v a b : ℤ) : ℂ) * z b) =
      ((∑ a, u a * l a : ℤ) : ℂ) * (∑ b, (v b : ℂ) * z b) +
        ((∑ b, v b * l b : ℤ) : ℂ) * (∑ a, (u a : ℂ) * z a) := by
    simp only [linPairMatrix_apply, Int.cast_add, Int.cast_mul, Int.cast_sum, mul_add, add_mul,
      Finset.sum_add_distrib, ← hmul]
    congr 1 <;> exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hq k, hq l, hlz, zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul,
    zpow_mul, show (-cexp (-(π : ℂ) * I * (τ : ℂ))) ^ (2 : ℤ) = cexp (-2 * (π : ℂ) * I * (τ : ℂ)) by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, sq, neg_mul_neg, ← Complex.exp_add]
      congr 1; ring, ← Complex.exp_int_mul, ← Complex.exp_add]; congr 1; push_cast; ring

/-- Embedding an $x$-permutation `w : Equiv.Perm (Fin m)` into `Equiv.Perm (Fin (m + p))`. -/
def liftPerm (w : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + p)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr w (Equiv.refl (Fin p)))).trans finSumFinEquiv
@[simp] theorem liftPerm_castAdd (w : Equiv.Perm (Fin m)) (j : Fin m) :
    liftPerm (p := p) w (Fin.castAdd p j) = Fin.castAdd p (w j) := by
  simp [liftPerm, ← finSumFinEquiv_apply_left]
@[simp] theorem liftPerm_natAdd (w : Equiv.Perm (Fin m)) (a : Fin p) :
    liftPerm (p := p) w (Fin.natAdd m a) = Fin.natAdd m a := by
  simp [liftPerm, ← finSumFinEquiv_apply_right]
@[simp] theorem liftPerm_one : liftPerm (m := m) (p := p) 1 = 1 := by
  ext k; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
theorem liftPerm_mul (u v : Equiv.Perm (Fin m)) :
    liftPerm (p := p) (u * v) = liftPerm u * liftPerm v := by
  ext k; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
@[simp] theorem liftPerm_inv (w : Equiv.Perm (Fin m)) :
    (liftPerm (p := p) w)⁻¹ = liftPerm w⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [← liftPerm_mul, mul_inv_cancel, liftPerm_one])

/-- Induced left action of `w : Equiv.Perm (Fin m)` on `(m + p) × (m + p)` bundle-type matrices. -/
def permMatrixAct (w : Equiv.Perm (Fin m)) (A : Matrix (Fin (m + p)) (Fin (m + p)) ℤ) :
    Matrix (Fin (m + p)) (Fin (m + p)) ℤ :=
  Matrix.of fun a b ↦ A ((liftPerm w)⁻¹ a) ((liftPerm w)⁻¹ b)
@[simp] theorem permMatrixAct_apply (w : Equiv.Perm (Fin m))
    (A : Matrix (Fin (m + p)) (Fin (m + p)) ℤ) (a b : Fin (m + p)) :
    permMatrixAct w A a b = A ((liftPerm w)⁻¹ a) ((liftPerm w)⁻¹ b) := by rfl
@[simp] theorem permMatrixAct_one (A : Matrix (Fin (m + p)) (Fin (m + p)) ℤ) :
    permMatrixAct (1 : Equiv.Perm (Fin m)) A = A := by ext a b; simp
theorem permMatrixAct_mul (u v : Equiv.Perm (Fin m)) (A : Matrix (Fin (m + p)) (Fin (m + p)) ℤ) :
    permMatrixAct (u * v) A = permMatrixAct u (permMatrixAct v A) := by
  ext a b; simp [liftPerm_mul, Equiv.Perm.mul_apply]
theorem permMatrixAct_isSymm (w : Equiv.Perm (Fin m))
    {A : Matrix (Fin (m + p)) (Fin (m + p)) ℤ} (hA : A.IsSymm) : (permMatrixAct w A).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, permMatrixAct_apply]; exact congrFun (congrFun hA _) _

/-- Precomposing a pure function by `liftPerm w` transforms its type by `permMatrixAct w`. -/
theorem IsPureOfType.comp_liftPerm {τ : UpperHalfPlane}
    {A : Matrix (Fin (m + p)) (Fin (m + p)) ℤ} {f : (Fin (m + p) → ℂ) → ℂ}
    (hf : IsPureOfType τ A f) (w : Equiv.Perm (Fin m)) :
    IsPureOfType τ (permMatrixAct w A) (fun z ↦ f (z ∘ liftPerm w)) := fun k l z ↦ by
  have h := hf (k ∘ liftPerm w) (l ∘ liftPerm w) (z ∘ liftPerm w)
  simp only [Function.comp_apply] at h
  change f (fun j ↦ z (liftPerm w j) + (k (liftPerm w j) : ℂ) + (l (liftPerm w j) : ℂ) * (τ : ℂ)) =
    lineBundleFactor τ (permMatrixAct w A) k l z * f (z ∘ liftPerm w)
  rw [h]; congr 1; rw [lineBundleFactor_def, lineBundleFactor_def]
  have hre : ∀ {R : Type} [AddCommMonoid R] (g : Fin (m + p) → Fin (m + p) → R),
      (∑ a, ∑ b, g a b) = ∑ a, ∑ b, g ((liftPerm w)⁻¹ a) ((liftPerm w)⁻¹ b) := fun g ↦ by
    rw [← Equiv.sum_comp (liftPerm w)⁻¹ (fun a ↦ ∑ b, g a b)]
    exact Finset.sum_congr rfl fun _ _ ↦ (Equiv.sum_comp (liftPerm w)⁻¹ (g _)).symm
  simp only [Function.comp_apply]
  congr 1
  · congr 1 <;> [congr 1; congr 1] <;>
      (rw [hre]; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, permMatrixAct_apply])
  · congr 2; rw [hre]; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, permMatrixAct_apply]

/-- Embed an $x$-vector `Fin m → ℤ` into `Fin (m + p) → ℤ`. -/
def embedX (c : Fin m → ℤ) : Fin (m + p) → ℤ := Fin.addCases c (fun _ ↦ 0)
/-- Embed a parameter vector `Fin p → ℤ` into `Fin (m + p) → ℤ`. -/
def embedY (d : Fin p → ℤ) : Fin (m + p) → ℤ := Fin.addCases (fun _ ↦ 0) d
@[simp] theorem embedX_castAdd (c : Fin m → ℤ) (j : Fin m) :
    embedX (p := p) c (Fin.castAdd p j) = c j := Fin.addCases_left j
@[simp] theorem embedX_natAdd (c : Fin m → ℤ) (a : Fin p) :
    embedX (p := p) c (Fin.natAdd m a) = 0 := Fin.addCases_right a
@[simp] theorem embedY_castAdd (d : Fin p → ℤ) (j : Fin m) :
    embedY (m := m) d (Fin.castAdd p j) = 0 := Fin.addCases_left j
@[simp] theorem embedY_natAdd (d : Fin p → ℤ) (a : Fin p) :
    embedY (m := m) d (Fin.natAdd m a) = d a := Fin.addCases_right a

/-- A symmetric bundle-type matrix on `Fin (m + p)` is *$x$-linear* if its $xx$-block vanishes. -/
def IsXLinearType (A : Matrix (Fin (m + p)) (Fin (m + p)) ℤ) : Prop :=
  A.IsSymm ∧ ∀ i j : Fin m, A (Fin.castAdd p i) (Fin.castAdd p j) = 0
theorem isXLinearType_iff (A : Matrix (Fin (m + p)) (Fin (m + p)) ℤ) :
    IsXLinearType A ↔ A.IsSymm ∧ ∀ i j : Fin m, A (Fin.castAdd p i) (Fin.castAdd p j) = 0 := by rfl

/-- The staircase weight vector $\rho_m = -\sum_{i=1}^m i\,x_i$ (`rhoVec m i = -(i + 1)`). -/
def rhoVec (m : ℕ) (i : Fin m) : ℤ := -((i.1 + 1 : ℕ) : ℤ)
theorem rhoVec_def (m : ℕ) (i : Fin m) : rhoVec m i = -((i.1 + 1 : ℕ) : ℤ) := by rfl

/-- Divided-difference operator $\partial_i c = c_i - c_{i+1}$. -/
def dividedDiff {V : Type*} [AddCommGroup V] (i : Fin (m - 1)) (c : Fin m → V) : V :=
  c (strand i) - c (strandSucc i)
theorem dividedDiff_def {V : Type*} [AddCommGroup V] (i : Fin (m - 1)) (c : Fin m → V) :
    dividedDiff i c = c (strand i) - c (strandSucc i) := by rfl
@[simp] theorem dividedDiff_rhoVec (i : Fin (m - 1)) : dividedDiff i (rhoVec m) = 1 := by
  simp only [dividedDiff_def, rhoVec_def, val_strand, val_strandSucc]; push_cast; ring

/-- $s_i(\rho_m) = \rho_m - (x_i - x_{i+1})$ coordinatewise. -/
theorem rhoVec_swap (i : Fin (m - 1)) (j : Fin m) :
    rhoVec m (transposition i j) =
      rhoVec m j - (if j = strand i then 1 else if j = strandSucc i then -1 else 0) := by
  by_cases h1 : j = strand i
  · subst h1; simp [transposition_apply_strand, rhoVec_def, val_strand, val_strandSucc]; ring
  · by_cases h2 : j = strandSucc i
    · subst h2; simp [h1, transposition_apply_strandSucc, rhoVec_def, val_strand, val_strandSucc]
    · rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]

/-- Matrix representing the bundle type $\rho_m h$ where $h$ is coordinate `Fin.natAdd m ih`. -/
def rhoMatrix (m p : ℕ) (ih : Fin p) : Matrix (Fin (m + p)) (Fin (m + p)) ℤ :=
  linPairMatrix (embedX (rhoVec m)) (embedY (Pi.single ih (1 : ℤ)))
theorem rhoMatrix_def (m p : ℕ) (ih : Fin p) :
    rhoMatrix m p ih = linPairMatrix (embedX (rhoVec m)) (embedY (Pi.single ih (1 : ℤ))) := by rfl

/-- Total-space elliptic Demazure operator acting on functions of `(x, y) : Fin (m + p) → ℂ`. -/
noncomputable def ellDemazureTotal (τ : UpperHalfPlane) (m p : ℕ) (ih : Fin p)
    (i : Fin (m - 1)) (ν : Fin p → ℤ) (f : (Fin (m + p) → ℂ) → ℂ) : (Fin (m + p) → ℂ) → ℂ :=
  fun z ↦
    ellF τ (z (Fin.castAdd p (strandSucc i)) - z (Fin.castAdd p (strand i)))
        (∑ a : Fin p, (ν a : ℂ) * z (Fin.natAdd m a)) * f z +
      ellF τ (z (Fin.castAdd p (strand i)) - z (Fin.castAdd p (strandSucc i)))
        (z (Fin.natAdd m ih)) * f (z ∘ liftPerm (transposition i))
theorem ellDemazureTotal_def (τ : UpperHalfPlane) (m p : ℕ) (ih : Fin p) (i : Fin (m - 1))
    (ν : Fin p → ℤ) (f : (Fin (m + p) → ℂ) → ℂ) (z : Fin (m + p) → ℂ) :
    ellDemazureTotal τ m p ih i ν f z =
      ellF τ (z (Fin.castAdd p (strandSucc i)) - z (Fin.castAdd p (strand i)))
          (∑ a : Fin p, (ν a : ℂ) * z (Fin.natAdd m a)) * f z +
        ellF τ (z (Fin.castAdd p (strand i)) - z (Fin.castAdd p (strandSucc i)))
          (z (Fin.natAdd m ih)) * f (z ∘ liftPerm (transposition i)) := by rfl

/-- `ellDemazureTotal` agrees pointwise with `ellDemazure (normTheta τ)` on the $x$-slice. -/
theorem ellDemazureTotal_eq_ellDemazure (τ : UpperHalfPlane) (m p : ℕ) (ih : Fin p)
    (i : Fin (m - 1)) (ν : Fin p → ℤ) (f : (Fin (m + p) → ℂ) → ℂ) (z : Fin (m + p) → ℂ) :
    ellDemazureTotal τ m p ih i ν f z =
      ellDemazure (normTheta τ) (z (Fin.natAdd m ih)) i
        (∑ a : Fin p, (ν a : ℂ) * z (Fin.natAdd m a))
        (fun x ↦ f (Fin.addCases x (fun a ↦ z (Fin.natAdd m a))))
        (fun j ↦ z (Fin.castAdd p j)) := by
  rw [ellDemazureTotal_def, ellDemazure_def, ellF_eq_ellDelta_normTheta, ellF_eq_ellDelta_normTheta,
    show Fin.addCases (fun j ↦ z (Fin.castAdd p j)) (fun a ↦ z (Fin.natAdd m a)) = z by
      ext k; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k,
    show Fin.addCases ((fun j ↦ z (Fin.castAdd p j)) ∘ transposition i)
      (fun a ↦ z (Fin.natAdd m a)) = z ∘ liftPerm (transposition i) by
      ext k; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k]

/-- Admissible parameter $\nu = \partial_i(\mathrm{type}(f)) - h$ (Lemma `wzor_na_nu`). -/
def admissibleNu (ih : Fin p) (A : Matrix (Fin (m + p)) (Fin (m + p)) ℤ) (i : Fin (m - 1)) :
    Fin p → ℤ :=
  fun a ↦ A (Fin.castAdd p (strand i)) (Fin.natAdd m a) -
    A (Fin.castAdd p (strandSucc i)) (Fin.natAdd m a) - (Pi.single ih (1 : ℤ) : Fin p → ℤ) a
theorem admissibleNu_def (ih : Fin p) (A : Matrix (Fin (m + p)) (Fin (m + p)) ℤ)
    (i : Fin (m - 1)) (a : Fin p) :
    admissibleNu ih A i a = A (Fin.castAdd p (strand i)) (Fin.natAdd m a) -
      A (Fin.castAdd p (strandSucc i)) (Fin.natAdd m a) - (Pi.single ih (1 : ℤ) : Fin p → ℤ) a := by
  rfl

private def diffXVec (i : Fin (m - 1)) : Fin (m + p) → ℤ :=
  embedX (Pi.single (strandSucc i) 1 - Pi.single (strand i) 1)
private theorem sum_diffXVec (i : Fin (m - 1)) (z : Fin (m + p) → ℂ) :
    (∑ a, (diffXVec (p := p) i a : ℂ) * z a) =
      z (Fin.castAdd p (strandSucc i)) - z (Fin.castAdd p (strand i)) := by
  rw [Fin.sum_univ_add]; simp [diffXVec, Pi.single_apply, sub_mul, Finset.sum_sub_distrib]
private theorem sum_embedY (d : Fin p → ℤ) (z : Fin (m + p) → ℂ) :
    (∑ a, (embedY (m := m) d a : ℂ) * z a) = ∑ a : Fin p, (d a : ℂ) * z (Fin.natAdd m a) := by
  rw [Fin.sum_univ_add]; simp

private theorem ellDemazureTotal_summand1_isPure (τ : UpperHalfPlane)
    {A : Matrix (Fin (m + p)) (Fin (m + p)) ℤ} (i : Fin (m - 1)) (ν : Fin p → ℤ)
    {f : (Fin (m + p) → ℂ) → ℂ} (hf : IsPureOfType τ A f) :
    IsPureOfType τ (linPairMatrix (diffXVec i) (embedY ν) + A)
      (fun z ↦ ellF τ (z (Fin.castAdd p (strandSucc i)) - z (Fin.castAdd p (strand i)))
        (∑ a : Fin p, (ν a : ℂ) * z (Fin.natAdd m a)) * f z) := by
  convert (ellF_linear_isPureOfType τ (diffXVec (p := p) i) (embedY ν)).mul hf using 1
  funext z; rw [sum_diffXVec, sum_embedY]

private theorem ellDemazureTotal_summand2_isPure (τ : UpperHalfPlane)
    {A : Matrix (Fin (m + p)) (Fin (m + p)) ℤ} (ih : Fin p) (i : Fin (m - 1))
    {f : (Fin (m + p) → ℂ) → ℂ} (hf : IsPureOfType τ A f) :
    IsPureOfType τ
      (linPairMatrix (-diffXVec i) (embedY (Pi.single ih 1)) +
        permMatrixAct (transposition i) A)
      (fun z ↦ ellF τ (z (Fin.castAdd p (strand i)) - z (Fin.castAdd p (strandSucc i)))
        (z (Fin.natAdd m ih)) * f (z ∘ liftPerm (transposition i))) := by
  convert (ellF_linear_isPureOfType τ (-diffXVec (p := p) i) (embedY (Pi.single ih 1))).mul
    (hf.comp_liftPerm (transposition i)) using 1
  funext z
  rw [show (∑ a, ((-diffXVec (p := p) i) a : ℂ) * z a) =
        z (Fin.castAdd p (strand i)) - z (Fin.castAdd p (strandSucc i)) by
        simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, sum_diffXVec]; ring,
    show (∑ a, (embedY (m := m) (Pi.single ih (1 : ℤ)) a : ℂ) * z a) = z (Fin.natAdd m ih) by
        rw [sum_embedY]; simp [Pi.single_apply]]

private theorem symm_matrix_ext_blocks {M₁ M₂ : Matrix (Fin (m + p)) (Fin (m + p)) ℤ}
    (h1 : M₁.IsSymm) (h2 : M₂.IsSymm)
    (hxx : ∀ j k : Fin m,
      M₁ (Fin.castAdd p j) (Fin.castAdd p k) = M₂ (Fin.castAdd p j) (Fin.castAdd p k))
    (hxy : ∀ j : Fin m, ∀ s : Fin p,
      M₁ (Fin.castAdd p j) (Fin.natAdd m s) = M₂ (Fin.castAdd p j) (Fin.natAdd m s))
    (hyy : ∀ r s : Fin p,
      M₁ (Fin.natAdd m r) (Fin.natAdd m s) = M₂ (Fin.natAdd m r) (Fin.natAdd m s)) :
    M₁ = M₂ := by
  ext a b; refine Fin.addCases (fun j ↦ ?_) (fun r ↦ ?_) a <;>
    refine Fin.addCases (fun k ↦ ?_) (fun s ↦ ?_) b
  · exact hxx j k
  · exact hxy j s
  · rw [← congrFun (congrFun h1 _) _, ← congrFun (congrFun h2 _) _]; exact hxy k r
  · exact hyy r s

/-- **Lemma `wzor_na_nu` (forward) & Corollary**: $\mathcal{C}_i^\nu(f)$ is pure of type
$s_i(A - \rho_m h) + \rho_m h$ when $\nu = \partial_i(A) - h$. -/
theorem ellDemazureTotal_isPureOfType (τ : UpperHalfPlane) (ih : Fin p)
    {A : Matrix (Fin (m + p)) (Fin (m + p)) ℤ} (hA : IsXLinearType A)
    (i : Fin (m - 1)) {f : (Fin (m + p) → ℂ) → ℂ} (hf : IsPureOfType τ A f) :
    IsPureOfType τ
      (permMatrixAct (transposition i) (A - rhoMatrix m p ih) + rhoMatrix m p ih)
      (ellDemazureTotal τ m p ih i (admissibleNu ih A i) f) := by
  have h1 := ellDemazureTotal_summand1_isPure τ i (admissibleNu ih A i) hf
  have h2 := ellDemazureTotal_summand2_isPure τ ih i hf
  have hinv := transposition_inv i; have hne := strand_ne_strandSucc i
  have hs2 : (linPairMatrix (-diffXVec (p := p) i) (embedY (Pi.single ih 1)) +
      permMatrixAct (transposition i) A).IsSymm :=
    (linPairMatrix_isSymm _ _).add (permMatrixAct_isSymm _ hA.1)
  have h2eq : linPairMatrix (-diffXVec (p := p) i) (embedY (Pi.single ih 1)) +
      permMatrixAct (transposition i) A =
      permMatrixAct (transposition i) (A - rhoMatrix m p ih) + rhoMatrix m p ih := by
    refine symm_matrix_ext_blocks hs2 ((permMatrixAct_isSymm _ (hA.1.sub
      (linPairMatrix_isSymm _ _))).add (linPairMatrix_isSymm _ _))
      (fun _ _ ↦ by simp [diffXVec, rhoMatrix, hinv]) (fun j s ↦ ?_)
      (fun _ _ ↦ by simp [diffXVec, rhoMatrix, hinv])
    have hsw := rhoVec_swap i j
    simp only [Matrix.add_apply, Matrix.sub_apply, linPairMatrix_apply, Pi.neg_apply, diffXVec,
      embedX_castAdd, embedX_natAdd, embedY_castAdd, embedY_natAdd, permMatrixAct_apply,
      liftPerm_inv, hinv, liftPerm_castAdd, liftPerm_natAdd, rhoMatrix, Pi.sub_apply, mul_zero,
      zero_mul]
    by_cases hj1 : j = strand i
    · subst hj1; simp [Pi.single_apply, hne.symm] at hsw ⊢; split_ifs <;> linarith
    · by_cases hj2 : j = strandSucc i
      · subst hj2; simp [Pi.single_apply, hj1] at hsw ⊢; split_ifs <;> linarith
      · simp [Pi.single_apply, hj1, hj2] at hsw ⊢; split_ifs <;> linarith
  have h1eq : linPairMatrix (diffXVec i) (embedY (admissibleNu ih A i)) + A =
      linPairMatrix (-diffXVec i) (embedY (Pi.single ih 1)) +
        permMatrixAct (transposition i) A := by
    refine symm_matrix_ext_blocks ((linPairMatrix_isSymm _ _).add hA.1) hs2
      (fun _ _ ↦ by simp [diffXVec, hinv, hA.2]) (fun j s ↦ ?_)
      (fun _ _ ↦ by simp [diffXVec, hinv])
    simp only [Matrix.add_apply, linPairMatrix_apply, Pi.neg_apply, diffXVec, embedX_castAdd,
      embedX_natAdd, embedY_castAdd, embedY_natAdd, permMatrixAct_apply, liftPerm_inv, hinv,
      liftPerm_castAdd, liftPerm_natAdd, admissibleNu_def, Pi.sub_apply, mul_zero, zero_mul,
      add_zero]
    by_cases hj1 : j = strand i
    · subst hj1; simp [Pi.single_apply, hne.symm, transposition_apply_strand]; split_ifs <;> ring
    · by_cases hj2 : j = strandSucc i
      · subst hj2; simp [Pi.single_apply, hj1, transposition_apply_strandSucc]; split_ifs <;> ring
      · rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
        simp [Pi.single_apply, hj1, hj2]
  rw [← h2eq]; rw [h1eq] at h1; exact h1.add h2

/-- **Lemma `wzor_na_nu` (converse)**: if $\mathcal{C}_i^\nu(f)$ is pure of symmetric type $B$
and both summands are not identically zero, then $\nu = \partial_i(A) - h$. -/
theorem admissibleNu_of_ellDemazureTotal_isPureOfType (τ : UpperHalfPlane) (ih : Fin p)
    {A B : Matrix (Fin (m + p)) (Fin (m + p)) ℤ} (hA : IsXLinearType A) (hB : B.IsSymm)
    (i : Fin (m - 1)) (ν : Fin p → ℤ) {f : (Fin (m + p) → ℂ) → ℂ} (hf : IsPureOfType τ A f)
    (hpure : IsPureOfType τ B (ellDemazureTotal τ m p ih i ν f))
    (h1ne : ∃ z₁, ellF τ (z₁ (Fin.castAdd p (strandSucc i)) - z₁ (Fin.castAdd p (strand i)))
      (∑ a : Fin p, (ν a : ℂ) * z₁ (Fin.natAdd m a)) * f z₁ ≠ 0)
    (h2ne : ∃ z₂, ellF τ (z₂ (Fin.castAdd p (strand i)) - z₂ (Fin.castAdd p (strandSucc i)))
      (z₂ (Fin.natAdd m ih)) * f (z₂ ∘ liftPerm (transposition i)) ≠ 0) :
    ν = admissibleNu ih A i := by
  have heq := eq_of_add_isPureOfType τ ((linPairMatrix_isSymm _ _).add hA.1)
    ((linPairMatrix_isSymm _ _).add (permMatrixAct_isSymm _ hA.1)) hB
    (ellDemazureTotal_summand1_isPure τ i ν hf) (ellDemazureTotal_summand2_isPure τ ih i hf)
    hpure h1ne h2ne
  have hinv := transposition_inv i; funext a
  have h := congrFun (congrFun heq (Fin.castAdd p (strand i))) (Fin.natAdd m a)
  simp only [Matrix.add_apply, linPairMatrix_apply, Pi.neg_apply, diffXVec, embedX_castAdd,
    embedX_natAdd, embedY_castAdd, embedY_natAdd, permMatrixAct_apply, liftPerm_inv, hinv,
    liftPerm_castAdd, liftPerm_natAdd, transposition_apply_strand, Pi.sub_apply, Pi.single_apply,
    ↓reduceIte, mul_zero, zero_mul, add_zero] at h
  rw [admissibleNu_def]; simp only [Pi.single_apply, strand_ne_strandSucc i, ↓reduceIte] at h ⊢
  split_ifs at h ⊢ <;> linarith

/-- Normalized total-space elliptic Demazure operator $\overline{\mathcal{C}}_i^\nu$. -/
noncomputable def ellDemazureBarTotal (τ : UpperHalfPlane) (m p : ℕ) (ih : Fin p)
    (i : Fin (m - 1)) (ν : Fin p → ℤ) (f : (Fin (m + p) → ℂ) → ℂ) : (Fin (m + p) → ℂ) → ℂ :=
  fun z ↦ (ellF τ (∑ a : Fin p, (ν a : ℂ) * z (Fin.natAdd m a)) (z (Fin.natAdd m ih)))⁻¹ *
    ellDemazureTotal τ m p ih i ν f z
theorem ellDemazureBarTotal_def (τ : UpperHalfPlane) (m p : ℕ) (ih : Fin p) (i : Fin (m - 1))
    (ν : Fin p → ℤ) (f : (Fin (m + p) → ℂ) → ℂ) (z : Fin (m + p) → ℂ) :
    ellDemazureBarTotal τ m p ih i ν f z =
      (ellF τ (∑ a : Fin p, (ν a : ℂ) * z (Fin.natAdd m a)) (z (Fin.natAdd m ih)))⁻¹ *
        ellDemazureTotal τ m p ih i ν f z := by rfl

/-- Purity of $\overline{\mathcal{C}}_i^\nu(f)$ shifts the $yy$-block by $-\nu h$. -/
theorem ellDemazureBarTotal_isPureOfType (τ : UpperHalfPlane) (ih : Fin p)
    {A : Matrix (Fin (m + p)) (Fin (m + p)) ℤ} (hA : IsXLinearType A)
    (i : Fin (m - 1)) {f : (Fin (m + p) → ℂ) → ℂ} (hf : IsPureOfType τ A f) :
    IsPureOfType τ
      (permMatrixAct (transposition i) (A - rhoMatrix m p ih) + rhoMatrix m p ih -
        linPairMatrix (embedY (admissibleNu ih A i)) (embedY (Pi.single ih 1)))
      (ellDemazureBarTotal τ m p ih i (admissibleNu ih A i) f) := by
  have hden : IsPureOfType τ
      (-linPairMatrix (embedY (admissibleNu ih A i)) (embedY (Pi.single ih 1)))
      (fun z ↦ (ellF τ (∑ a : Fin p, (admissibleNu ih A i a : ℂ) * z (Fin.natAdd m a))
        (z (Fin.natAdd m ih)))⁻¹) := by
    convert (ellF_linear_isPureOfType τ
      (embedY (m := m) (admissibleNu ih A i)) (embedY (Pi.single ih 1))).inv using 1
    funext z; rw [sum_embedY, sum_embedY]; simp [Pi.single_apply]
  have hmul := hden.mul (ellDemazureTotal_isPureOfType τ ih hA i hf)
  rwa [neg_add_eq_sub] at hmul

end Purity

/-! ### 3. Cocycle $\varphi_w$, Tits reduction, and Theorem `wyznaczenienu` (Section 12) -/

section Cocycle
variable {m : ℕ} {V : Type*} [AddCommGroup V]

/-- Inversion cocycle $\varphi_w(\alpha) = \sum_{i < j,\, w(i) > w(j)} (\alpha_i - \alpha_j)$. -/
def phiCocycle (w : Equiv.Perm (Fin m)) (α : Fin m → V) : V :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ w p.2 < w p.1), (α p.1 - α p.2)
theorem phiCocycle_def (w : Equiv.Perm (Fin m)) (α : Fin m → V) :
    phiCocycle w α =
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ w p.2 < w p.1),
        (α p.1 - α p.2) := by rfl

/-- Telescoping formula $\varphi_w(\alpha) = \sum_i (w(i) - i)\,\alpha_i$. -/
theorem phiCocycle_eq_sum (w : Equiv.Perm (Fin m)) (α : Fin m → V) :
    phiCocycle w α = ∑ i : Fin m, ((w i).1 - (i.1 : ℤ)) • α i := by
  rw [phiCocycle_def, Finset.sum_sub_distrib,
    show (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ w p.2 < w p.1), α p.1) =
        ∑ i : Fin m, ((Finset.univ.filter fun j : Fin m ↦ i < j ∧ w j < w i).card : ℤ) • α i by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_ite, ← natCast_zsmul],
    show (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ w p.2 < w p.1), α p.2) =
        ∑ i : Fin m, ((Finset.univ.filter fun j : Fin m ↦ j < i ∧ w i < w j).card : ℤ) • α i by
      rw [Finset.sum_filter, Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_ite, ← natCast_zsmul],
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sub_eq_add_neg, ← neg_zsmul, ← add_zsmul, ← sub_eq_add_neg]; congr 1
  have hAB : (Finset.univ.filter fun j : Fin m ↦ j < i ∧ w j < w i).card +
      (Finset.univ.filter fun j : Fin m ↦ i < j ∧ w j < w i).card = (w i).1 := by
    rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1.1 h2.1),
      show (Finset.univ.filter fun j : Fin m ↦ j < i ∧ w j < w i) ∪
          (Finset.univ.filter fun j : Fin m ↦ i < j ∧ w j < w i) =
          Finset.univ.filter fun j : Fin m ↦ w j < w i by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.elim And.right And.right, fun h ↦
          (lt_or_gt_of_ne (fun hj ↦ by subst hj; exact lt_irrefl _ h)).imp (⟨·, h⟩) (⟨·, h⟩)⟩,
      show (Finset.univ.filter fun j : Fin m ↦ w j < w i).card = (Finset.Iio (w i)).card from
        Finset.card_bij (fun j _ ↦ w j) (fun _ hj ↦ by simpa using hj)
          (fun _ _ _ _ h ↦ w.injective h) (fun k hk ↦ ⟨w⁻¹ k, by simpa using hk, by simp⟩)]
    exact Fin.card_Iio (w i)
  have hAC : (Finset.univ.filter fun j : Fin m ↦ j < i ∧ w j < w i).card +
      (Finset.univ.filter fun j : Fin m ↦ j < i ∧ w i < w j).card = i.1 := by
    rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1.2 h2.2),
      show (Finset.univ.filter fun j : Fin m ↦ j < i ∧ w j < w i) ∪
          (Finset.univ.filter fun j : Fin m ↦ j < i ∧ w i < w j) = Finset.Iio i by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Iio]
        exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
          (lt_or_gt_of_ne (fun hw ↦ (ne_of_lt h) (w.injective hw))).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩]
    exact Fin.card_Iio i
  omega

@[simp] theorem phiCocycle_one (α : Fin m → V) : phiCocycle (1 : Equiv.Perm (Fin m)) α = 0 := by
  simp [phiCocycle_eq_sum]
@[simp] theorem phiCocycle_transposition (i : Fin (m - 1)) (α : Fin m → V) :
    phiCocycle (transposition i) α = α (strand i) - α (strandSucc i) := by
  rw [phiCocycle_def, show Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2 ∧
      transposition i p.2 < transposition i p.1) = {(strand i, strandSucc i)} by
    ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ ↦ eq_strand_of_transposition_lt h1 h2, fun ⟨ha, hb⟩ ↦ by
      subst ha; subst hb; simp [Fin.lt_def, transposition_apply_strand,
        transposition_apply_strandSucc, val_strand, val_strandSucc]⟩, Finset.sum_singleton]

/-- **Cocycle law** $\varphi_{wv}(\alpha) = \varphi_w(v \cdot \alpha) + \varphi_v(\alpha)$. -/
theorem phiCocycle_mul (w v : Equiv.Perm (Fin m)) (α : Fin m → V) :
    phiCocycle (w * v) α = phiCocycle w (fun k ↦ α (v⁻¹ k)) + phiCocycle v α := by
  rw [phiCocycle_eq_sum, phiCocycle_eq_sum, phiCocycle_eq_sum]
  have h1 : (∑ k : Fin m, ((w k).1 - (k.1 : ℤ)) • α (v⁻¹ k)) =
      ∑ i : Fin m, ((w (v i)).1 - ((v i).1 : ℤ)) • α i :=
    Fintype.sum_equiv v.symm _ _ fun k ↦ by simp
  rw [h1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← add_zsmul]; congr 1; simp [Equiv.Perm.mul_apply]

/-- Sequence of admissible Demazure parameters $\nu_1, \dots, \nu_\ell$ along a word `ω`. -/
noncomputable def wordParams (α : Fin m → V) : List (Fin (m - 1)) → List V
  | [] => []
  | i :: ω =>
      let w' := (TauCeti.permCoxeterSystem m).wordProd ω
      (α (w'⁻¹ (strand i)) - α (w'⁻¹ (strandSucc i))) :: wordParams α ω
@[simp] theorem wordParams_nil (α : Fin m → V) : wordParams α [] = [] := by rfl
@[simp] theorem wordParams_cons (α : Fin m → V) (i : Fin (m - 1)) (ω : List (Fin (m - 1))) :
    wordParams α (i :: ω) =
      (α (((TauCeti.permCoxeterSystem m).wordProd ω)⁻¹ (strand i)) -
        α (((TauCeti.permCoxeterSystem m).wordProd ω)⁻¹ (strandSucc i))) :: wordParams α ω := by rfl
theorem wordParams_append (α : Fin m → V) (ω₁ ω₂ : List (Fin (m - 1))) :
    wordParams α (ω₁ ++ ω₂) =
      wordParams (fun k ↦ α (((TauCeti.permCoxeterSystem m).wordProd ω₂)⁻¹ k)) ω₁ ++
        wordParams α ω₂ := by
  induction ω₁ with
  | nil => rfl
  | cons i ω₁ ih => simp only [List.cons_append, wordParams_cons, CoxeterSystem.wordProd_append,
      mul_inv_rev, Equiv.Perm.mul_apply, ih]

end Cocycle

section WordOps
variable {K : Type*} [Field K] {m : ℕ}

/-- Composition of elliptic Demazure operators along a word `ω` with parameters `wordParams α ω`. -/
noncomputable def ellDemazureWord (θ : K → K) (h : K) (α : Fin m → K) :
    List (Fin (m - 1)) → ((Fin m → K) → K) → (Fin m → K) → K
  | [], f => f
  | i :: ω, f =>
      let w' := (TauCeti.permCoxeterSystem m).wordProd ω
      ellDemazure θ h i (α (w'⁻¹ (strand i)) - α (w'⁻¹ (strandSucc i)))
        (ellDemazureWord θ h α ω f)
@[simp] theorem ellDemazureWord_nil (θ : K → K) (h : K) (α : Fin m → K) (f : (Fin m → K) → K) :
    ellDemazureWord θ h α [] f = f := by rfl
@[simp] theorem ellDemazureWord_cons (θ : K → K) (h : K) (α : Fin m → K) (i : Fin (m - 1))
    (ω : List (Fin (m - 1))) (f : (Fin m → K) → K) :
    ellDemazureWord θ h α (i :: ω) f = ellDemazure θ h i
      (α (((TauCeti.permCoxeterSystem m).wordProd ω)⁻¹ (strand i)) -
        α (((TauCeti.permCoxeterSystem m).wordProd ω)⁻¹ (strandSucc i)))
      (ellDemazureWord θ h α ω f) := by rfl

/-- Composition of normalized elliptic Demazure operators along a word `ω`. -/
noncomputable def ellDemazureBarWord (θ : K → K) (h : K) (α : Fin m → K) :
    List (Fin (m - 1)) → ((Fin m → K) → K) → (Fin m → K) → K
  | [], f => f
  | i :: ω, f =>
      let w' := (TauCeti.permCoxeterSystem m).wordProd ω
      ellDemazureBar θ h i (α (w'⁻¹ (strand i)) - α (w'⁻¹ (strandSucc i)))
        (ellDemazureBarWord θ h α ω f)
@[simp] theorem ellDemazureBarWord_nil (θ : K → K) (h : K) (α : Fin m → K) (f : (Fin m → K) → K) :
    ellDemazureBarWord θ h α [] f = f := by rfl
@[simp] theorem ellDemazureBarWord_cons (θ : K → K) (h : K) (α : Fin m → K) (i : Fin (m - 1))
    (ω : List (Fin (m - 1))) (f : (Fin m → K) → K) :
    ellDemazureBarWord θ h α (i :: ω) f = ellDemazureBar θ h i
      (α (((TauCeti.permCoxeterSystem m).wordProd ω)⁻¹ (strand i)) -
        α (((TauCeti.permCoxeterSystem m).wordProd ω)⁻¹ (strandSucc i)))
      (ellDemazureBarWord θ h α ω f) := by rfl

/-- Normalization relation between `ellDemazureWord` and `ellDemazureBarWord`. -/
theorem ellDemazureWord_eq_prod_mul_barWord (θ : K → K) (h : K) (α : Fin m → K)
    (ω : List (Fin (m - 1))) (f : (Fin m → K) → K) (x : Fin m → K)
    (hden : ∀ ν ∈ wordParams α ω, ellDelta θ ν h ≠ 0) :
    ellDemazureWord θ h α ω f x =
      ((wordParams α ω).map fun ν ↦ ellDelta θ ν h).prod * ellDemazureBarWord θ h α ω f x := by
  induction ω generalizing x with
  | nil => simp
  | cons i ω ih =>
      simp only [wordParams_cons, List.mem_cons, forall_eq_or_imp] at hden
      simp only [ellDemazureWord_cons, ellDemazureBarWord_cons, wordParams_cons, List.map_cons,
        List.prod_cons, ellDemazureBar_def]
      rw [show ellDemazureWord θ h α ω f = fun y ↦ ((wordParams α ω).map fun ν ↦
          ellDelta θ ν h).prod * ellDemazureBarWord θ h α ω f y from funext fun y ↦ ih y hden.2,
        ellDemazure_const_mul, ← mul_assoc, mul_right_comm _ _ _⁻¹, mul_inv_cancel₀ hden.1, one_mul]

end WordOps

/-- Tits downward reduction relation on type-$A$ words, generated by braid moves and
adjacent-square cancellations. -/
inductive TitsRed {m : ℕ} : List (Fin (m - 1)) → List (Fin (m - 1)) → Prop
  | braid {ω ω'} : CoxeterSystem.IsBraidMove (CoxeterMatrix.A (m - 1)) ω ω' → TitsRed ω ω'
  | cancel (pre suf : List (Fin (m - 1))) (i : Fin (m - 1)) :
      TitsRed (pre ++ [i, i] ++ suf) (pre ++ suf)
  | refl (ω) : TitsRed ω ω
  | trans {ω₁ ω₂ ω₃} : TitsRed ω₁ ω₂ → TitsRed ω₂ ω₃ → TitsRed ω₁ ω₃

private theorem TitsRed.cons {m : ℕ} (i : Fin (m - 1)) {ω ω' : List (Fin (m - 1))}
    (h : TitsRed ω ω') : TitsRed (i :: ω) (i :: ω') := by
  induction h with
  | braid hb => exact .braid (hb.append_left [i])
  | cancel pre suf k => exact .cancel (i :: pre) suf k
  | refl _ => exact .refl _
  | trans _ _ a b => exact .trans a b
private theorem TitsRed.of_braidEquivalent {m : ℕ} {ω ω' : List (Fin (m - 1))}
    (h : CoxeterSystem.BraidEquivalent (CoxeterMatrix.A (m - 1)) ω ω') : TitsRed ω ω' :=
  (CoxeterSystem.BraidEquivalent.induction_on (P := fun a b ↦ TitsRed a b ∧ TitsRed b a) h
    (fun hm ↦ ⟨.braid hm, .braid hm.symm⟩) (fun _ ↦ ⟨.refl _, .refl _⟩)
    (fun ih ↦ ⟨ih.2, ih.1⟩) (fun ih1 ih2 ↦ ⟨.trans ih1.1 ih2.1, .trans ih2.2 ih1.2⟩)).1

/-- Every type-$A$ word reduces via `TitsRed` to a reduced word with the same permutation. -/
theorem exists_titsRed_reduced {m : ℕ} (ω : List (Fin (m - 1))) :
    ∃ σ, (TauCeti.permCoxeterSystem m).IsReduced σ ∧
      (TauCeti.permCoxeterSystem m).wordProd σ = (TauCeti.permCoxeterSystem m).wordProd ω ∧
      TitsRed ω σ := by
  let cs := TauCeti.permCoxeterSystem m
  induction ω with
  | nil => exact ⟨[], by simp [CoxeterSystem.IsReduced, CoxeterSystem.length_one], rfl, .refl _⟩
  | cons i ω ih =>
      obtain ⟨σ', hred', hprod', htits'⟩ := ih
      by_cases hdesc : cs.IsLeftDescent (cs.wordProd σ') i
      · obtain ⟨j, _, heq, hred_er⟩ := cs.exchangeCondition hred' hdesc
        let τ := σ'.eraseIdx j
        have hred_iτ := cs.isReduced_cons_of_isLeftDescent hdesc hred_er heq.symm
        have hprod_iτ : cs.wordProd (i :: τ) = cs.wordProd σ' := by
          rw [CoxeterSystem.wordProd_cons, ← heq, cs.simple_mul_simple_cancel_left]
        have hbe := TauCeti.braidEquivalent_of_isReduced_wordProd_eq cs hred' hred_iτ hprod_iτ.symm
        exact ⟨τ, hred_er, by rw [CoxeterSystem.wordProd_cons, ← hprod', heq], .trans
          (htits'.cons i) (.trans ((TitsRed.of_braidEquivalent hbe).cons i) (.cancel [] τ i))⟩
      · exact ⟨i :: σ', cs.isReduced_cons_of_not_isLeftDescent hdesc hred' rfl,
          by rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons, hprod'], htits'.cons i⟩

private theorem wordProd_cancel {m : ℕ} (i : Fin (m - 1)) (suf : List (Fin (m - 1))) :
    (TauCeti.permCoxeterSystem m).wordProd ([i, i] ++ suf) =
      (TauCeti.permCoxeterSystem m).wordProd suf := by
  rw [List.cons_append, List.cons_append, List.nil_append, CoxeterSystem.wordProd_cons,
    CoxeterSystem.wordProd_cons, CoxeterSystem.simple_mul_simple_cancel_left]
private theorem braidWord_A_cases {m : ℕ} (i j : Fin (m - 1)) :
    (i = j ∧ CoxeterSystem.braidWord (CoxeterMatrix.A (m - 1)) i j = [i]) ∨
    ((j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) ∧
      CoxeterSystem.braidWord (CoxeterMatrix.A (m - 1)) i j = [j, i, j] ∧
      CoxeterSystem.braidWord (CoxeterMatrix.A (m - 1)) j i = [i, j, i]) ∨
    ((i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) ∧
      CoxeterSystem.braidWord (CoxeterMatrix.A (m - 1)) i j = [i, j] ∧
      CoxeterSystem.braidWord (CoxeterMatrix.A (m - 1)) j i = [j, i]) := by
  have h1 : ∀ a b : Fin (m - 1), CoxeterSystem.alternatingWord a b 1 = [b] := fun _ _ ↦ by
    rw [CoxeterSystem.alternatingWord_succ']; rfl
  have h2 : ∀ a b : Fin (m - 1), CoxeterSystem.alternatingWord a b 2 = [a, b] := fun _ _ ↦ by
    rw [CoxeterSystem.alternatingWord_succ', h1]; simp
  have h3 : ∀ a b : Fin (m - 1), CoxeterSystem.alternatingWord a b 3 = [b, a, b] := fun _ _ ↦ by
    rw [CoxeterSystem.alternatingWord_succ', h2]; simp
  have hbw : ∀ a b n, CoxeterMatrix.A (m - 1) a b = n →
      CoxeterSystem.braidWord (CoxeterMatrix.A (m - 1)) a b =
        CoxeterSystem.alternatingWord a b n := fun _ _ _ hn ↦ by
    change CoxeterSystem.alternatingWord _ _ _ = _; rw [hn]
  by_cases hij : i = j
  · subst hij; exact Or.inl ⟨rfl, by rw [hbw _ _ 1 (CoxeterMatrix.diagonal _ _)]; exact h1 i i⟩
  · by_cases hadj : j.1 = i.1 + 1 ∨ i.1 = j.1 + 1
    · have hm : CoxeterMatrix.A (m - 1) i j = 3 := by
        rcases hadj with h | h <;> simp [CoxeterMatrix.A, hij, h]
      exact Or.inr (Or.inl ⟨hadj, by rw [hbw _ _ 3 hm]; exact h3 i j,
        by rw [hbw _ _ 3 (by rw [CoxeterMatrix.symmetric, hm])]; exact h3 j i⟩)
    · have hdist : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := by
        have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); omega
      have hm : CoxeterMatrix.A (m - 1) i j = 2 := by
        simp [CoxeterMatrix.A, hij, show ¬(j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) by omega]
      exact Or.inr (Or.inr ⟨hdist, by rw [hbw _ _ 2 hm]; exact h2 i j,
        by rw [hbw _ _ 2 (by rw [CoxeterMatrix.symmetric, hm])]; exact h2 j i⟩)
private theorem wordParams_braid3 {m : ℕ} {V : Type*} [AddCommGroup V] (β : Fin m → V)
    {i j : Fin (m - 1)} (hij : j.1 = i.1 + 1) :
    wordParams β [i, j, i] =
      [β (strandSucc i) - β (strandSucc j), β (strand i) - β (strandSucc j),
        β (strand i) - β (strandSucc i)] ∧
    wordParams β [j, i, j] =
      [β (strand i) - β (strandSucc i), β (strand i) - β (strandSucc j),
        β (strandSucc i) - β (strandSucc j)] := by
  obtain ⟨hsj, hsi_i2, hsj_i0, hsj_i1, hsj_i2, _⟩ := braid3_transposition hij
  constructor <;> simp only [wordParams_cons, wordParams_nil, CoxeterSystem.wordProd_cons,
    CoxeterSystem.wordProd_nil, TauCeti.permCoxeterSystem_simple, mul_one, mul_inv_rev, inv_one,
    transposition_inv, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, hsj,
    transposition_apply_strand, transposition_apply_strandSucc, hsi_i2, hsj_i0, hsj_i1, hsj_i2]

/-- A type-$A$ braid move permutes the parameter list `wordParams α ω`. -/
theorem isBraidMove_wordParams_perm {m : ℕ} {V : Type*} [AddCommGroup V] (α : Fin m → V)
    {ω ω' : List (Fin (m - 1))}
    (h : CoxeterSystem.IsBraidMove (CoxeterMatrix.A (m - 1)) ω ω') :
    (wordParams α ω).Perm (wordParams α ω') := by
  cases h with
  | mk pre suf i j =>
      simp only [List.append_assoc, wordParams_append, CoxeterSystem.wordProd_append,
        CoxeterSystem.wordProd_braidWord_eq]
      refine List.Perm.append_left _ (List.Perm.append_right _ ?_)
      let β : Fin m → V := fun k ↦ α (((TauCeti.permCoxeterSystem m).wordProd suf)⁻¹ k)
      rcases braidWord_A_cases i j with ⟨rfl, _⟩ | ⟨hadj, h1, h2⟩ | ⟨hdist, h1, h2⟩
      · exact List.Perm.refl _
      · rw [h1, h2]; rcases hadj with hij | hij
        · obtain ⟨e1, e2⟩ := wordParams_braid3 β hij; rw [e1, e2]
          exact List.reverse_perm [β (strandSucc i) - β (strandSucc j),
            β (strand i) - β (strandSucc j), β (strand i) - β (strandSucc i)]
        · obtain ⟨e1, e2⟩ := wordParams_braid3 β hij; rw [e1, e2]
          exact (List.reverse_perm [β (strandSucc j) - β (strandSucc i),
            β (strand j) - β (strandSucc i), β (strand j) - β (strandSucc j)]).symm
      · rw [h1, h2]
        obtain ⟨hi1, hi2⟩ := transposition_apply_of_dist hdist
        obtain ⟨hj1, hj2⟩ := transposition_apply_of_dist hdist.symm
        simp only [wordParams_cons, wordParams_nil, CoxeterSystem.wordProd_cons,
          CoxeterSystem.wordProd_nil, TauCeti.permCoxeterSystem_simple, mul_one, inv_one,
          transposition_inv, Equiv.Perm.one_apply, hi1, hi2, hj1, hj2]
        exact List.Perm.swap _ _ []

/-- `TitsRed` can only shrink the multiset of parameters `wordParams α ω`. -/
theorem titsRed_wordParams_subset {m : ℕ} {V : Type*} [AddCommGroup V] (α : Fin m → V)
    {ω σ : List (Fin (m - 1))} (h : TitsRed ω σ) :
    ∀ ν ∈ wordParams α σ, ν ∈ wordParams α ω := by
  induction h with
  | braid hb => exact fun ν hν ↦ (isBraidMove_wordParams_perm α hb).mem_iff.mpr hν
  | cancel pre suf i =>
      intro ν hν
      simp only [List.append_assoc, wordParams_append, wordProd_cancel, List.mem_append] at hν ⊢
      exact hν.elim Or.inl (fun h2 ↦ Or.inr (Or.inr h2))
  | refl _ => exact fun _ h ↦ h
  | trans _ _ ih1 ih2 => exact fun ν hν ↦ ih1 ν (ih2 ν hν)

section PresentationIndep
variable {K : Type*} [Field K] {m : ℕ}
private theorem ellDemazureWord_append (θ : K → K) (h : K) (α : Fin m → K)
    (ω₁ ω₂ : List (Fin (m - 1))) (f : (Fin m → K) → K) :
    ellDemazureWord θ h α (ω₁ ++ ω₂) f =
      ellDemazureWord θ h (fun k ↦ α (((TauCeti.permCoxeterSystem m).wordProd ω₂)⁻¹ k)) ω₁
        (ellDemazureWord θ h α ω₂ f) := by
  induction ω₁ with
  | nil => rfl
  | cons i ω₁ ih => simp only [List.cons_append, ellDemazureWord_cons,
      CoxeterSystem.wordProd_append, mul_inv_rev, Equiv.Perm.mul_apply, ih]
private theorem ellDemazureBarWord_append (θ : K → K) (h : K) (α : Fin m → K)
    (ω₁ ω₂ : List (Fin (m - 1))) (f : (Fin m → K) → K) :
    ellDemazureBarWord θ h α (ω₁ ++ ω₂) f =
      ellDemazureBarWord θ h (fun k ↦ α (((TauCeti.permCoxeterSystem m).wordProd ω₂)⁻¹ k)) ω₁
        (ellDemazureBarWord θ h α ω₂ f) := by
  induction ω₁ with
  | nil => rfl
  | cons i ω₁ ih => simp only [List.cons_append, ellDemazureBarWord_cons,
      CoxeterSystem.wordProd_append, mul_inv_rev, Equiv.Perm.mul_apply, ih]
private theorem ellDemazureWord_congr_perm (θ : K → K) (h : K) (α : Fin m → K)
    (ω : List (Fin (m - 1))) {g₁ g₂ : (Fin m → K) → K} {x : Fin m → K}
    (hg : ∀ w : Equiv.Perm (Fin m), g₁ (x ∘ w) = g₂ (x ∘ w)) (w : Equiv.Perm (Fin m)) :
    ellDemazureWord θ h α ω g₁ (x ∘ w) = ellDemazureWord θ h α ω g₂ (x ∘ w) := by
  induction ω generalizing w with
  | nil => exact hg w
  | cons i ω ih => simp only [ellDemazureWord_cons, ellDemazure_def]; rw [ih w,
      show (x ∘ w) ∘ transposition i = x ∘ (w * transposition i) from rfl, ih _]
private theorem ellDemazureBarWord_congr_perm (θ : K → K) (h : K) (α : Fin m → K)
    (ω : List (Fin (m - 1))) {g₁ g₂ : (Fin m → K) → K} {x : Fin m → K}
    (hg : ∀ w : Equiv.Perm (Fin m), g₁ (x ∘ w) = g₂ (x ∘ w)) (w : Equiv.Perm (Fin m)) :
    ellDemazureBarWord θ h α ω g₁ (x ∘ w) = ellDemazureBarWord θ h α ω g₂ (x ∘ w) := by
  induction ω generalizing w with
  | nil => exact hg w
  | cons i ω ih =>
      simp only [ellDemazureBarWord_cons, ellDemazureBar_def, ellDemazure_def]
      rw [ih w, show (x ∘ w) ∘ transposition i = x ∘ (w * transposition i) from rfl, ih _]
private theorem ellDemazureWord_eq_of_isBraidMove {θ : K → K} [IsOddRiemannTheta θ] {h : K}
    (α : Fin m → K) {ω ω' : List (Fin (m - 1))}
    (hb : CoxeterSystem.IsBraidMove (CoxeterMatrix.A (m - 1)) ω ω') (f : (Fin m → K) → K)
    {x : Fin m → K} (hx : ∀ a b : Fin m, a ≠ b → θ (x a - x b) ≠ 0) (hh : θ h ≠ 0)
    (hpar : ∀ ν ∈ wordParams α ω, θ ν ≠ 0) (w : Equiv.Perm (Fin m)) :
    ellDemazureWord θ h α ω f (x ∘ w) = ellDemazureWord θ h α ω' f (x ∘ w) := by
  cases hb with
  | mk pre suf i j =>
      simp only [List.append_assoc, ellDemazureWord_append, CoxeterSystem.wordProd_append,
        CoxeterSystem.wordProd_braidWord_eq]
      refine ellDemazureWord_congr_perm θ h _ pre (fun u ↦ ?_) w
      let β : Fin m → K := fun k ↦ α (((TauCeti.permCoxeterSystem m).wordProd suf)⁻¹ k)
      have hβ : ∀ ν ∈ wordParams β (CoxeterSystem.braidWord (CoxeterMatrix.A (m - 1)) i j),
          θ ν ≠ 0 := fun ν hν ↦ hpar ν (by
        simp only [List.append_assoc, wordParams_append, List.mem_append]; exact Or.inr (Or.inl hν))
      have hxu : ∀ a b : Fin m, a ≠ b → θ ((x ∘ u) a - (x ∘ u) b) ≠ 0 :=
        fun a b hab ↦ hx (u a) (u b) (fun h' ↦ hab (u.injective h'))
      have h3 : ∀ {a b : Fin (m - 1)}, b.1 = a.1 + 1 → (∀ ν ∈ wordParams β [a, b, a], θ ν ≠ 0) →
          ellDemazureWord θ h β [a, b, a] (ellDemazureWord θ h α suf f) (x ∘ u) =
            ellDemazureWord θ h β [b, a, b] (ellDemazureWord θ h α suf f) (x ∘ u) := by
        intro a b hab hmem
        obtain ⟨e1, _⟩ := wordParams_braid3 β hab; rw [e1] at hmem
        obtain ⟨hsb, hsa_b2, hsb_a0, hsb_a1, hsb_b2, _⟩ := braid3_transposition hab
        have hsum : β (strand a) - β (strandSucc b) =
            (β (strand a) - β (strandSucc a)) + (β (strandSucc a) - β (strandSucc b)) := by ring
        simp only [ellDemazureWord_cons, ellDemazureWord_nil, CoxeterSystem.wordProd_cons,
          CoxeterSystem.wordProd_nil, TauCeti.permCoxeterSystem_simple, mul_one, mul_inv_rev,
          inv_one, transposition_inv, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, hsb,
          transposition_apply_strand, transposition_apply_strandSucc, hsa_b2, hsb_a0, hsb_a1,
          hsb_b2, hsum]
        exact ellDemazure_braid (θ := θ) hab _ (x ∘ u)
          (hxu _ _ (Ne.symm (strand_ne_strandSucc a)))
          (hxu _ _ (Ne.symm (by rw [← hsb]; exact strand_ne_strandSucc b)))
          (hxu _ _ (Ne.symm (strand_ne_strandSucc_of_succ hab.symm))) hh
          (hmem _ (by simp)) (hmem _ (by simp)) (by rw [← hsum]; exact hmem _ (by simp))
      rcases braidWord_A_cases i j with ⟨rfl, _⟩ | ⟨hadj, h1, h2⟩ | ⟨hdist, h1, h2⟩
      · rfl
      · rw [h1, h2]; rw [h1] at hβ; rcases hadj with hij | hij
        · exact (h3 hij fun ν hν ↦ hβ ν (by
            obtain ⟨e1, e2⟩ := wordParams_braid3 β hij; rw [e2]; rw [e1] at hν
            exact (List.reverse_perm _).mem_iff.mpr hν)).symm
        · exact h3 hij hβ
      · rw [h1, h2]
        obtain ⟨hi1, hi2⟩ := transposition_apply_of_dist hdist
        obtain ⟨hj1, hj2⟩ := transposition_apply_of_dist hdist.symm
        simp only [ellDemazureWord_cons, ellDemazureWord_nil, CoxeterSystem.wordProd_cons,
          CoxeterSystem.wordProd_nil, TauCeti.permCoxeterSystem_simple, mul_one, inv_one,
          transposition_inv, Equiv.Perm.one_apply, hi1, hi2, hj1, hj2]
        exact congrFun (ellDemazure_comm_of_dist θ h hdist _ _ _) (x ∘ u)
private theorem ellDemazureBarWord_eq_of_titsRed {θ : K → K} [IsOddRiemannTheta θ] {h : K}
    (α : Fin m → K) {ω σ : List (Fin (m - 1))} (ht : TitsRed ω σ) (f : (Fin m → K) → K)
    {x : Fin m → K} (hx : ∀ a b : Fin m, a ≠ b → θ (x a - x b) ≠ 0) (hh : θ h ≠ 0)
    (hpar : ∀ ν ∈ wordParams α ω, θ ν ≠ 0 ∧ θ (ν + h) ≠ 0) (w : Equiv.Perm (Fin m)) :
    ellDemazureBarWord θ h α ω f (x ∘ w) = ellDemazureBarWord θ h α σ f (x ∘ w) := by
  induction ht with
  | refl _ => rfl
  | trans h1 _ ih1 ih2 =>
      rw [ih1 hpar, ih2 fun ν hν ↦ hpar ν (titsRed_wordParams_subset α h1 ν hν)]
  | @braid ω₁ ω₂ hb =>
      have hden1 : ∀ ν ∈ wordParams α ω₁, ellDelta θ ν h ≠ 0 := fun ν hν ↦ by
        rw [ellDelta_def]; exact div_ne_zero (hpar ν hν).2 (mul_ne_zero (hpar ν hν).1 hh)
      have hperm := isBraidMove_wordParams_perm α hb
      have hden2 : ∀ ν ∈ wordParams α ω₂, ellDelta θ ν h ≠ 0 :=
        fun ν hν ↦ hden1 ν (hperm.mem_iff.mpr hν)
      have hprod_ne : ((wordParams α ω₁).map fun ν ↦ ellDelta θ ν h).prod ≠ 0 :=
        List.prod_ne_zero fun hc ↦ by
          rcases List.mem_map.mp hc with ⟨ν, hν, h0⟩; exact hden1 ν hν h0
      have hw := ellDemazureWord_eq_of_isBraidMove α hb f hx hh (fun ν hν ↦ (hpar ν hν).1) w
      rw [ellDemazureWord_eq_prod_mul_barWord _ _ _ _ _ _ hden1,
        ellDemazureWord_eq_prod_mul_barWord _ _ _ _ _ _ hden2, (hperm.map _).prod_eq] at hw
      exact mul_left_cancel₀ (by rwa [← (hperm.map _).prod_eq]) hw
  | cancel pre suf i =>
      simp only [List.append_assoc, ellDemazureBarWord_append, wordProd_cancel]
      refine ellDemazureBarWord_congr_perm θ h _ pre (fun u ↦ ?_) w
      let β : Fin m → K := fun k ↦ α (((TauCeti.permCoxeterSystem m).wordProd suf)⁻¹ k)
      have h1 := hpar (β (strand i) - β (strandSucc i)) (by
        simp only [List.append_assoc, wordParams_append, wordParams_cons, wordParams_nil,
          CoxeterSystem.wordProd_nil, inv_one, Equiv.Perm.one_apply, List.mem_append, List.mem_cons]
        exact Or.inr (Or.inl (Or.inr (Or.inl rfl))))
      have h2 := hpar (-(β (strand i) - β (strandSucc i))) (by
        simp only [List.append_assoc, wordParams_append, wordParams_cons, wordParams_nil,
          CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil, TauCeti.permCoxeterSystem_simple,
          mul_one, transposition_inv, transposition_apply_strand, transposition_apply_strandSucc,
          List.mem_append, List.mem_cons]; exact Or.inr (Or.inl (Or.inl (by ring))))
      simp only [ellDemazureBarWord_cons, ellDemazureBarWord_nil, CoxeterSystem.wordProd_cons,
        CoxeterSystem.wordProd_nil, TauCeti.permCoxeterSystem_simple, mul_one, inv_one,
        transposition_inv, Equiv.Perm.one_apply, transposition_apply_strand,
        transposition_apply_strandSucc]
      rw [show β (strandSucc i) - β (strand i) = -(β (strand i) - β (strandSucc i)) by ring]
      have hq := ellDemazureBar_quad (θ := θ) i (ellDemazureBarWord θ h α suf f) (x ∘ u)
        (hx _ _ (fun h' ↦ (strand_ne_strandSucc i).symm (u.injective h'))) hh h2.1 h2.2
        (by rw [neg_neg]; exact h1.2)
      rwa [neg_neg] at hq

/-- **Theorem `wyznaczenienu`, Part 1 (normalized presentation independence)**:
`ellDemazureBarWord θ h α ω f x` depends only on `wordProd ω`, not on the presentation `ω`. -/
theorem ellDemazureBarWord_eq_of_wordProd_eq {θ : K → K} [IsOddRiemannTheta θ] {h : K}
    (α : Fin m → K) {ω₁ ω₂ : List (Fin (m - 1))}
    (hprod : (TauCeti.permCoxeterSystem m).wordProd ω₁ =
      (TauCeti.permCoxeterSystem m).wordProd ω₂) (f : (Fin m → K) → K) (x : Fin m → K)
    (hx : ∀ a b : Fin m, a ≠ b → θ (x a - x b) ≠ 0) (hh : θ h ≠ 0)
    (hpar₁ : ∀ ν ∈ wordParams α ω₁, θ ν ≠ 0 ∧ θ (ν + h) ≠ 0)
    (hpar₂ : ∀ ν ∈ wordParams α ω₂, θ ν ≠ 0 ∧ θ (ν + h) ≠ 0) :
    ellDemazureBarWord θ h α ω₁ f x = ellDemazureBarWord θ h α ω₂ f x := by
  obtain ⟨σ₁, hred₁, hp₁, ht₁⟩ := exists_titsRed_reduced ω₁
  obtain ⟨σ₂, hred₂, hp₂, ht₂⟩ := exists_titsRed_reduced ω₂
  have hbe := TauCeti.braidEquivalent_of_isReduced_wordProd_eq (TauCeti.permCoxeterSystem m)
    hred₁ hred₂ (hp₁.trans (hprod.trans hp₂.symm))
  exact (ellDemazureBarWord_eq_of_titsRed α ht₁ f hx hh hpar₁ 1).trans
    ((ellDemazureBarWord_eq_of_titsRed α (TitsRed.of_braidEquivalent hbe) f hx hh
      (fun ν hν ↦ hpar₁ ν (titsRed_wordParams_subset α ht₁ ν hν)) 1).trans
      (ellDemazureBarWord_eq_of_titsRed α ht₂ f hx hh hpar₂ 1).symm)

/-- **Unnormalized presentation independence on reduced words**: for any two reduced words
`ω₁, ω₂` with equal permutation, `ellDemazureWord θ h α ω₁ f x = ellDemazureWord θ h α ω₂ f x`. -/
theorem ellDemazureWord_eq_of_isReduced {θ : K → K} [IsOddRiemannTheta θ] {h : K}
    (α : Fin m → K) {ω₁ ω₂ : List (Fin (m - 1))}
    (hred₁ : (TauCeti.permCoxeterSystem m).IsReduced ω₁)
    (hred₂ : (TauCeti.permCoxeterSystem m).IsReduced ω₂)
    (hprod : (TauCeti.permCoxeterSystem m).wordProd ω₁ =
      (TauCeti.permCoxeterSystem m).wordProd ω₂) (f : (Fin m → K) → K) (x : Fin m → K)
    (hx : ∀ a b : Fin m, a ≠ b → θ (x a - x b) ≠ 0) (hh : θ h ≠ 0)
    (hpar : ∀ ν ∈ wordParams α ω₁, θ ν ≠ 0) :
    ellDemazureWord θ h α ω₁ f x = ellDemazureWord θ h α ω₂ f x := by
  have hbe := TauCeti.braidEquivalent_of_isReduced_wordProd_eq (TauCeti.permCoxeterSystem m)
    hred₁ hred₂ hprod
  exact (CoxeterSystem.BraidEquivalent.induction_on
    (P := fun a b ↦ (wordParams α a).Perm (wordParams α b) ∧
      ((∀ ν ∈ wordParams α a, θ ν ≠ 0) → ∀ w : Equiv.Perm (Fin m),
        ellDemazureWord θ h α a f (x ∘ w) = ellDemazureWord θ h α b f (x ∘ w))) hbe
    (fun hm ↦ ⟨isBraidMove_wordParams_perm α hm,
      fun ha w ↦ ellDemazureWord_eq_of_isBraidMove α hm f hx hh ha w⟩)
    (fun _ ↦ ⟨.refl _, fun _ _ ↦ rfl⟩)
    (fun ih ↦ ⟨ih.1.symm, fun hb w ↦ (ih.2 (fun ν hν ↦ hb ν (ih.1.mem_iff.mp hν)) w).symm⟩)
    (fun ih1 ih2 ↦ ⟨ih1.1.trans ih2.1, fun ha w ↦
      (ih1.2 ha w).trans (ih2.2 (fun ν hν ↦ ha ν (ih1.1.mem_iff.mpr hν)) w)⟩)).2 hpar 1

end PresentationIndep

/-- Composition of total-space normalized elliptic Demazure operators along a word `ω`. -/
noncomputable def ellDemazureBarWordTotal (τ : UpperHalfPlane) (m p : ℕ) (ih : Fin p)
    (α : Fin m → Fin p → ℤ) :
    List (Fin (m - 1)) → ((Fin (m + p) → ℂ) → ℂ) → (Fin (m + p) → ℂ) → ℂ
  | [], f => f
  | i :: ω, f =>
      let w' := (TauCeti.permCoxeterSystem m).wordProd ω
      ellDemazureBarTotal τ m p ih i
        (fun a ↦ α (w'⁻¹ (strand i)) a - α (w'⁻¹ (strandSucc i)) a)
        (ellDemazureBarWordTotal τ m p ih α ω f)
@[simp] theorem ellDemazureBarWordTotal_nil (τ : UpperHalfPlane) (m p : ℕ) (ih : Fin p)
    (α : Fin m → Fin p → ℤ) (f : (Fin (m + p) → ℂ) → ℂ) :
    ellDemazureBarWordTotal τ m p ih α [] f = f := by rfl
@[simp] theorem ellDemazureBarWordTotal_cons (τ : UpperHalfPlane) (m p : ℕ) (ih : Fin p)
    (α : Fin m → Fin p → ℤ) (i : Fin (m - 1)) (ω : List (Fin (m - 1)))
    (f : (Fin (m + p) → ℂ) → ℂ) :
    ellDemazureBarWordTotal τ m p ih α (i :: ω) f = ellDemazureBarTotal τ m p ih i
      (fun a ↦ α (((TauCeti.permCoxeterSystem m).wordProd ω)⁻¹ (strand i)) a -
        α (((TauCeti.permCoxeterSystem m).wordProd ω)⁻¹ (strandSucc i)) a)
      (ellDemazureBarWordTotal τ m p ih α ω f) := by rfl

/-- **Theorem `wyznaczenienu`, Part 2 (bundle-type formula)**: if $A$ is $x$-linear, $f$ is pure
of type $A$, and $\alpha_j = (A - \rho_m h)_{x_j, \cdot}$, then $\overline{\mathcal{C}}_\omega(f)$
is pure of type $w(A - \rho_m h) + \rho_m h - \varphi_w(\alpha)\,h$ where
$w = \mathrm{wordProd}(\omega)$. -/
theorem ellDemazureBarWordTotal_isPureOfType (τ : UpperHalfPlane) {m p : ℕ} (ih : Fin p)
    {A : Matrix (Fin (m + p)) (Fin (m + p)) ℤ} (hA : IsXLinearType A)
    {f : (Fin (m + p) → ℂ) → ℂ} (hf : IsPureOfType τ A f) (ω : List (Fin (m - 1))) :
    let α : Fin m → Fin p → ℤ :=
      fun j a ↦ A (Fin.castAdd p j) (Fin.natAdd m a) -
        rhoVec m j * (Pi.single ih (1 : ℤ) : Fin p → ℤ) a
    let w := (TauCeti.permCoxeterSystem m).wordProd ω
    IsPureOfType τ
      (permMatrixAct w (A - rhoMatrix m p ih) + rhoMatrix m p ih -
        linPairMatrix (embedY (phiCocycle w α)) (embedY (Pi.single ih 1)))
      (ellDemazureBarWordTotal τ m p ih α ω f) := by
  intro α; induction ω with
  | nil =>
      simpa [CoxeterSystem.wordProd_nil, show embedY (m := m) (0 : Fin p → ℤ) = 0 from by
        ext k; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k] using hf
  | cons i ω ih_ω =>
      let w' := (TauCeti.permCoxeterSystem m).wordProd ω
      let A' := permMatrixAct w' (A - rhoMatrix m p ih) + rhoMatrix m p ih -
        linPairMatrix (embedY (phiCocycle w' α)) (embedY (Pi.single ih 1))
      have hA' : IsXLinearType A' :=
        ⟨((permMatrixAct_isSymm w' (hA.1.sub (linPairMatrix_isSymm _ _))).add
          (linPairMatrix_isSymm _ _)).sub (linPairMatrix_isSymm _ _),
          fun _ _ ↦ by simp [A', rhoMatrix, hA.2]⟩
      have hν : admissibleNu ih A' i =
          fun a ↦ α (w'⁻¹ (strand i)) a - α (w'⁻¹ (strandSucc i)) a := by
        funext a; have hd := dividedDiff_rhoVec (m := m) i; simp only [dividedDiff_def] at hd
        simp only [admissibleNu_def, A', α, Matrix.sub_apply, Matrix.add_apply,
          permMatrixAct_apply, liftPerm_inv, liftPerm_castAdd, liftPerm_natAdd, rhoMatrix,
          linPairMatrix_apply, embedX_castAdd, embedX_natAdd, embedY_castAdd, embedY_natAdd,
          mul_zero, zero_mul, add_zero]
        linear_combination ((Pi.single ih (1 : ℤ) : Fin p → ℤ) a) * hd
      have hstep := ellDemazureBarTotal_isPureOfType τ ih hA' i ih_ω; rw [hν] at hstep
      dsimp only; rw [ellDemazureBarWordTotal_cons]; convert hstep using 1
      have hpm_sub : ∀ M₁ M₂ : Matrix (Fin (m + p)) (Fin (m + p)) ℤ,
          permMatrixAct (transposition i) (M₁ - M₂) =
            permMatrixAct (transposition i) M₁ - permMatrixAct (transposition i) M₂ :=
        fun _ _ ↦ by ext _ _; rfl
      have hpm_y : ∀ u v : Fin p → ℤ,
          permMatrixAct (transposition i) (linPairMatrix (embedY (m := m) u) (embedY v)) =
            linPairMatrix (embedY u) (embedY v) := fun _ _ ↦ by
        ext a b; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) a <;>
          refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) b <;> simp
      have hcoc : phiCocycle ((TauCeti.permCoxeterSystem m).wordProd (i :: ω)) α =
          (fun a ↦ α (w'⁻¹ (strand i)) a - α (w'⁻¹ (strandSucc i)) a) + phiCocycle w' α := by
        rw [CoxeterSystem.wordProd_cons, TauCeti.permCoxeterSystem_simple, phiCocycle_mul,
          phiCocycle_transposition]; rfl
      have hemb : ∀ u₁ u₂ : Fin p → ℤ, embedY (m := m) (u₁ + u₂) = embedY u₁ + embedY u₂ :=
        fun _ _ ↦ by ext k; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
      rw [show A' - rhoMatrix m p ih = permMatrixAct w' (A - rhoMatrix m p ih) -
          linPairMatrix (embedY (phiCocycle w' α)) (embedY (Pi.single ih 1)) by
            simp only [A']; abel,
        hpm_sub, ← permMatrixAct_mul, hpm_y, hcoc, hemb, linPairMatrix_add_left,
        CoxeterSystem.wordProd_cons, TauCeti.permCoxeterSystem_simple]; abel

end Papers.arxiv_2404_08911
