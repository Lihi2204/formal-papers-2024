module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Michel, Jasper Nalbach, Pierre
   Mathonet, Naïm Zénaïdi, Christopher W. Brown, Erika Ábrahám, James H. Davenport, Matthew
   England, "On Projective Delineability", arXiv:2411.13300 (v1),
   https://arxiv.org/abs/2411.13300v1, DOI: https://doi.org/10.1109/SYNASC65383.2024.00015.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Topology.Algebra.Projectivization

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The Real Projective Line and Its $\mathrm{GL}(2, \mathbb{R})$-Action

This module formalizes Section 3.1 of Michel et al., *On Projective Delineability*
(`arXiv:2411.13300v1`), modeling the real projective line $\mathbb{RP}^1$ directly on Mathlib's
canonical `Projectivization ℝ (Fin 2 → ℝ)` with its quotient topology and `TauCeti` affine charts.

## Main declarations

- `Papers.arxiv_2411_13300.RP1`: the real projective line `ℙ ℝ (Fin 2 → ℝ)`.
- `Papers.arxiv_2411_13300.infty`: the point at infinity $(1 : 0) \in \mathbb{RP}^1$.
- `Papers.arxiv_2411_13300.iota`, `Papers.arxiv_2411_13300.phi`,
  `Papers.arxiv_2411_13300.phiInv`, `Papers.arxiv_2411_13300.phiHomeomorph`: the affine
  embedding $\iota(x) = (x, 1)$, $\varphi(x) = (x : 1)$, and its continuous inverse
  $\varphi^{-1} : \mathbb{RP}^1 \setminus \{\infty\} \to \mathbb{R}$.
- `Papers.arxiv_2411_13300.psiCircle`, `Papers.arxiv_2411_13300.psi`,
  `Papers.arxiv_2411_13300.psiHomeomorph`: the homeomorphism
  $\psi(x : y) = \frac{y}{x^2 + y^2}(x, y)$ from $\mathbb{RP}^1$ onto the circle
  $\{(u, v) \in \mathbb{R}^2 \mid u^2 + (v - 1/2)^2 = 1/4\}$.
- `Papers.arxiv_2411_13300.iotaA`, `Papers.arxiv_2411_13300.muA`,
  `Papers.arxiv_2411_13300.phiA`, `Papers.arxiv_2411_13300.phiAInv`,
  `Papers.arxiv_2411_13300.phiAHomeomorph`, `Papers.arxiv_2411_13300.phiAInv_phiA_eq_mobius`,
  `Papers.arxiv_2411_13300.analyticOnNhd_phiAInv_comp_phiA`: the action of
  $A \in \mathrm{GL}(2, \mathbb{R})$ on $\mathbb{RP}^1$ by self-homeomorphisms $\mu_A$,
  generalized affine charts $\varphi_A = \mu_A \circ \varphi$, inverse charts $(\varphi_A)^{-1}$,
  and real-analytic chart transitions.

## Source correspondence

- `preliminaries.tex`, Section `\label{sec:projline}` (lines 4–27):
  `RP1`, `infty`, `iota`, `phi`, `phiInv`, `phiHomeomorph`, `psi`, `psiHomeomorph`,
  `iotaA`, `muA`, `phiA`, `phiAInv`, `phiAHomeomorph`, `phiAInv_phiA_eq_mobius`,
  `analyticOnNhd_phiAInv_comp_phiA`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology Projectivization
open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_2411_13300

/-- The real projective line $\mathbb{RP}^1$, modeled as `Projectivization ℝ (Fin 2 → ℝ)`. -/
abbrev RP1 : Type := ℙ ℝ (Fin 2 → ℝ)

/-- Helper: a pair `(x, y)` is nonzero iff `x ≠ 0 ∨ y ≠ 0`. -/
lemma vec2_ne_zero_iff (x y : ℝ) : (![x, y] : Fin 2 → ℝ) ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by
  constructor
  · intro h
    by_contra hxy
    push Not at hxy
    apply h
    ext i
    fin_cases i <;> simp [hxy.1, hxy.2]
  · intro h h0
    rcases h with hx | hy
    · exact hx (by simpa using congrFun h0 0)
    · exact hy (by simpa using congrFun h0 1)

/-- The canonical point at infinity $\infty = (1 : 0) \in \mathbb{RP}^1$. -/
noncomputable def infty : RP1 :=
  mk ℝ ![1, 0] ((vec2_ne_zero_iff 1 0).2 (Or.inl one_ne_zero))

lemma infty_def :
    infty = mk ℝ ![1, 0] ((vec2_ne_zero_iff 1 0).2 (Or.inl one_ne_zero)) := rfl

/-- A point of $\mathbb{RP}^1$ equals $\infty$ iff the second homogeneous coordinate of any
representative vanishes. -/
lemma eq_infty_iff_mk (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    mk ℝ v hv = infty ↔ v 1 = 0 := by
  rw [infty_def, mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩
    have h1 := congrFun ha 1
    simpa using h1.symm
  · intro hv1
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i <;> simp [hv1]

/-- The affine open set $\mathbb{RP}^1 \setminus \{\infty\}$ equals
`Projectivization.affineOpen 1`. -/
lemma mem_affineOpen_one_iff_ne_infty (p : RP1) :
    p ∈ affineOpen (K := ℝ) (1 : Fin 2) ↔ p ≠ infty := by
  induction p using Projectivization.ind with
  | h v hv =>
    simp [mk_mem_affineOpen_iff, eq_infty_iff_mk]

/-- The standard affine line embedding $\iota : \mathbb{R} \to \mathbb{R}^2$, $x \mapsto (x, 1)$. -/
def iota (x : ℝ) : Fin 2 → ℝ := ![x, 1]

lemma iota_def (x : ℝ) : iota x = ![x, 1] := rfl

@[simp]
lemma iota_zero (x : ℝ) : iota x 0 = x := rfl

@[simp]
lemma iota_one (x : ℝ) : iota x 1 = 1 := rfl

lemma iota_ne_zero (x : ℝ) : iota x ≠ 0 :=
  (vec2_ne_zero_iff x 1).2 (Or.inr one_ne_zero)

lemma continuous_iota : Continuous iota := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_id
  · exact continuous_const

/-- The standard affine chart inverse $\varphi : \mathbb{R} \to \mathbb{RP}^1$,
$x \mapsto (x : 1)$. -/
noncomputable def phi (x : ℝ) : RP1 :=
  mk ℝ (iota x) (iota_ne_zero x)

lemma phi_def (x : ℝ) : phi x = mk ℝ (iota x) (iota_ne_zero x) := rfl

lemma phi_eq_affineChart_symm (x : ℝ) :
    phi x = (affineChart (K := ℝ) (n := 1) 1).symm (fun _ ↦ x) := by
  rw [phi_def, affineChart_symm_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

lemma continuous_phi : Continuous phi :=
  Projectivization.continuous_mk continuous_iota iota_ne_zero

lemma phi_ne_infty (x : ℝ) : phi x ≠ infty := by
  rw [phi_def, ne_eq, eq_infty_iff_mk]
  exact one_ne_zero

lemma phi_injective : Function.Injective phi := by
  intro x y hxy
  rw [phi_def, phi_def, mk_eq_mk_iff'] at hxy
  obtain ⟨a, ha⟩ := hxy
  have h1 : a = 1 := by simpa [iota] using congrFun ha 1
  have h0 : a * y = x := by simpa [iota] using congrFun ha 0
  rw [h1, one_mul] at h0
  exact h0.symm

/-- The inverse chart $\varphi^{-1} : \mathbb{RP}^1 \setminus \{\infty\} \to \mathbb{R}$ sending
$(x : y)$ ($y \neq 0$) to $x / y$. -/
noncomputable def phiInv (p : {p : RP1 // p ≠ infty}) : ℝ :=
  affineChart (K := ℝ) (n := 1) 1 p.1 0

lemma phiInv_def (p : {p : RP1 // p ≠ infty}) :
    phiInv p = affineChart (K := ℝ) (n := 1) 1 p.1 0 := rfl

@[simp]
lemma phiInv_mk (v : Fin 2 → ℝ) (hv : v ≠ 0) (hne : mk ℝ v hv ≠ infty) :
    phiInv ⟨mk ℝ v hv, hne⟩ = v 0 / v 1 := by
  simp [phiInv_def]

@[simp]
lemma phiInv_phi (x : ℝ) : phiInv ⟨phi x, phi_ne_infty x⟩ = x := by
  simp [phi_def]

@[simp]
lemma phi_phiInv (p : {p : RP1 // p ≠ infty}) : phi (phiInv p) = p.1 := by
  rcases p with ⟨p, hp⟩
  induction p using Projectivization.ind with
  | h v hv =>
    have hv1 : v 1 ≠ 0 := by rwa [ne_eq, eq_infty_iff_mk] at hp
    rw [phiInv_mk, phi_def, mk_eq_mk_iff']
    refine ⟨(v 1)⁻¹, ?_⟩
    ext i
    fin_cases i
    · simp [iota, div_eq_inv_mul]
    · simp [iota, inv_mul_cancel₀ hv1]

lemma continuous_phiInv : Continuous phiInv := by
  have hcont : ContinuousOn (fun p : RP1 ↦ affineChart (K := ℝ) (n := 1) 1 p 0)
      (affineOpen (K := ℝ) (1 : Fin 2)) :=
    (continuous_apply (0 : Fin 1)).comp_continuousOn (continuousOn_affineChart 1)
  have hsub : Continuous (fun p : affineOpen (K := ℝ) (1 : Fin 2) ↦
      affineChart (K := ℝ) (n := 1) 1 p.1 0) :=
    continuousOn_iff_continuous_domRestrict.1 hcont
  let e : {p : RP1 // p ≠ infty} → affineOpen (K := ℝ) (1 : Fin 2) :=
    fun p ↦ ⟨p.1, (mem_affineOpen_one_iff_ne_infty p.1).2 p.2⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  exact hsub.comp he

/-- Homeomorphism identifying $\mathbb{R}$ with $\mathbb{RP}^1 \setminus \{\infty\}$ via
$\varphi$. -/
noncomputable def phiHomeomorph : ℝ ≃ₜ {p : RP1 // p ≠ infty} where
  toFun x := ⟨phi x, phi_ne_infty x⟩
  invFun := phiInv
  left_inv := phiInv_phi
  right_inv p := Subtype.ext (phi_phiInv p)
  continuous_toFun := continuous_phi.subtype_mk phi_ne_infty
  continuous_invFun := continuous_phiInv

@[simp]
lemma phiHomeomorph_apply (x : ℝ) : (phiHomeomorph x : RP1) = phi x := rfl

@[simp]
lemma phiHomeomorph_symm_apply (p : {p : RP1 // p ≠ infty}) :
    phiHomeomorph.symm p = phiInv p := rfl

/-- The range of $\varphi : \mathbb{R} \to \mathbb{RP}^1$ is
$\mathbb{RP}^1 \setminus \{\infty\}$. -/
lemma range_phi : range phi = {infty}ᶜ := by
  ext p
  simp only [mem_range, mem_compl_iff, mem_singleton_iff]
  refine ⟨?_, fun hp ↦ ⟨phiInv ⟨p, hp⟩, phi_phiInv ⟨p, hp⟩⟩⟩
  rintro ⟨x, rfl⟩
  exact phi_ne_infty x

/-- The standard affine embedding $\varphi : \mathbb{R} \to \mathbb{RP}^1$ is an open
embedding. -/
lemma isOpenEmbedding_phi : IsOpenEmbedding phi := by
  have hopen : IsOpen ({infty}ᶜ : Set RP1) := isOpen_compl_singleton
  have hcomp : phi = Subtype.val ∘ phiHomeomorph := rfl
  rw [hcomp]
  exact hopen.isOpenEmbedding_subtypeVal.comp phiHomeomorph.isOpenEmbedding

/-- The affine line $\varphi(\mathbb{R})$ is dense in $\mathbb{RP}^1$. -/
lemma denseRange_phi : DenseRange phi := by
  rw [DenseRange, range_phi, dense_iff_closure_eq, eq_univ_iff_forall]
  intro p
  by_cases hp : p = infty
  · subst hp
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ phi (n + 1 : ℝ), fun n ↦ phi_ne_infty _, ?_⟩
    have hv : Tendsto (fun n : ℕ ↦ (![1, ((n : ℝ) + 1)⁻¹] : Fin 2 → ℝ)) atTop
        (𝓝 ![1, 0]) := by
      refine tendsto_pi_nhds.2 fun i ↦ ?_
      fin_cases i
      · simp
      · exact (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hmk : Tendsto (fun n : ℕ ↦ mk ℝ (![1, ((n : ℝ) + 1)⁻¹])
        ((vec2_ne_zero_iff _ _).2 (Or.inl one_ne_zero))) atTop (𝓝 infty) := by
      have hcont : Continuous (fun v : {v : Fin 2 → ℝ // v ≠ 0} ↦ mk' ℝ v) := continuous_mk'
      have hsub : Tendsto (fun n : ℕ ↦ (⟨![1, ((n : ℝ) + 1)⁻¹],
          (vec2_ne_zero_iff _ _).2 (Or.inl one_ne_zero)⟩ : {v : Fin 2 → ℝ // v ≠ 0}))
          atTop (𝓝 ⟨![1, 0], (vec2_ne_zero_iff 1 0).2 (Or.inl one_ne_zero)⟩) :=
        tendsto_subtype_rng.2 hv
      exact hcont.continuousAt.tendsto.comp hsub
    refine hmk.congr fun n ↦ ?_
    rw [phi_def, mk_eq_mk_iff']
    refine ⟨((n : ℝ) + 1)⁻¹, ?_⟩
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    ext i
    fin_cases i
    · simp [iota, inv_mul_cancel₀ hpos]
    · simp [iota]
  · exact subset_closure hp

/-! ### Homeomorphism $\psi : \mathbb{RP}^1 \simeq_t S^1$ -/

/-- The circle $C = \{(u, v) \in \mathbb{R}^2 \mid u^2 + (v - 1/2)^2 = 1/4\}$ receiving the
homeomorphism $\psi : \mathbb{RP}^1 \to C$ from Section 3.1. -/
def psiCircle : Set (ℝ × ℝ) :=
  {q | q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 4}

lemma mem_psiCircle_iff (q : ℝ × ℝ) :
    q ∈ psiCircle ↔ q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 4 := Iff.rfl

private lemma sum_sq_pos_of_vec2_ne_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    0 < v 0 ^ 2 + v 1 ^ 2 := by
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    fin_cases i <;> simp [h.1, h.2]
  rcases hne with h0 | h1
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)

/-- The map $\psi(x : y) = \frac{y}{x^2 + y^2}(x, y)$ from $\mathbb{RP}^1$ to $\mathbb{R}^2$. -/
noncomputable def psi (p : RP1) : ℝ × ℝ :=
  Projectivization.lift
    (fun v : {v : Fin 2 → ℝ // v ≠ 0} ↦
      (v.1 1 / (v.1 0 ^ 2 + v.1 1 ^ 2) * v.1 0, v.1 1 / (v.1 0 ^ 2 + v.1 1 ^ 2) * v.1 1))
    (fun a b t ht ↦ by
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact a.2 (by simpa using ht)
      have h0 : a.1 0 = t * b.1 0 := by simpa using congrFun ht 0
      have h1 : a.1 1 = t * b.1 1 := by simpa using congrFun ht 1
      have hdenom : b.1 0 ^ 2 + b.1 1 ^ 2 ≠ 0 := (sum_sq_pos_of_vec2_ne_zero b.2).ne'
      ext <;> dsimp <;> rw [h0, h1] <;> field_simp [ht0, hdenom])
    p

@[simp]
lemma psi_mk (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    psi (mk ℝ v hv) =
      (v 1 / (v 0 ^ 2 + v 1 ^ 2) * v 0, v 1 / (v 0 ^ 2 + v 1 ^ 2) * v 1) := rfl

lemma psi_mem_psiCircle (p : RP1) : psi p ∈ psiCircle := by
  induction p using Projectivization.ind with
  | h v hv =>
    have hdenom : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := (sum_sq_pos_of_vec2_ne_zero hv).ne'
    rw [psi_mk, mem_psiCircle_iff]
    dsimp
    field_simp [hdenom]
    ring

lemma continuous_psi : Continuous psi := by
  rw [Projectivization.continuous_iff]
  have h0 : Continuous (fun v : {v : Fin 2 → ℝ // v ≠ 0} ↦ v.1 0) :=
    (continuous_apply (0 : Fin 2)).comp continuous_subtype_val
  have h1 : Continuous (fun v : {v : Fin 2 → ℝ // v ≠ 0} ↦ v.1 1) :=
    (continuous_apply (1 : Fin 2)).comp continuous_subtype_val
  have hdenom : ∀ v : {v : Fin 2 → ℝ // v ≠ 0}, v.1 0 ^ 2 + v.1 1 ^ 2 ≠ 0 :=
    fun v ↦ (sum_sq_pos_of_vec2_ne_zero v.2).ne'
  refine Continuous.prodMk ?_ ?_
  · exact (h1.div ((h0.pow 2).add (h1.pow 2)) hdenom).mul h0
  · exact (h1.div ((h0.pow 2).add (h1.pow 2)) hdenom).mul h1

lemma psi_injective : Function.Injective psi := by
  intro p q hpq
  induction p using Projectivization.ind with
  | h v hv =>
    induction q using Projectivization.ind with
    | h w hw =>
      rw [psi_mk, psi_mk, Prod.mk.injEq] at hpq
      rcases hpq with ⟨hx, hy⟩
      have hdv : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := (sum_sq_pos_of_vec2_ne_zero hv).ne'
      have hdw : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := (sum_sq_pos_of_vec2_ne_zero hw).ne'
      by_cases hv1 : v 1 = 0
      · have hw1 : w 1 = 0 := by
          rw [hv1, zero_div, zero_mul] at hy
          have hsq : w 1 ^ 2 / (w 0 ^ 2 + w 1 ^ 2) = 0 := by
            have : w 1 / (w 0 ^ 2 + w 1 ^ 2) * w 1 = 0 := hy.symm
            linarith [show w 1 ^ 2 / (w 0 ^ 2 + w 1 ^ 2) =
              w 1 / (w 0 ^ 2 + w 1 ^ 2) * w 1 by ring]
          exact sq_eq_zero_iff.1 ((div_eq_zero_iff.1 hsq).resolve_right hdw)
        rw [eq_infty_iff_mk v hv |>.2 hv1, eq_infty_iff_mk w hw |>.2 hw1]
      · have hw1 : w 1 ≠ 0 := by
          intro hw1
          rw [hw1, zero_div, zero_mul] at hy
          have hsq : v 1 ^ 2 / (v 0 ^ 2 + v 1 ^ 2) = 0 := by
            linarith [show v 1 ^ 2 / (v 0 ^ 2 + v 1 ^ 2) =
              v 1 / (v 0 ^ 2 + v 1 ^ 2) * v 1 by ring]
          exact hv1 (sq_eq_zero_iff.1 ((div_eq_zero_iff.1 hsq).resolve_right hdv))
        have hratio : v 0 / v 1 = w 0 / w 1 := by
          have hdiv := congrArg₂ (· / ·) hx hy
          field_simp [hv1, hw1, hdv, hdw] at hdiv ⊢
          nlinarith [hdiv, hdv, hdw]
        rw [mk_eq_mk_iff']
        refine ⟨v 1 / w 1, ?_⟩
        ext i
        fin_cases i
        · change v 1 / w 1 * w 0 = v 0
          field_simp [hv1, hw1] at hratio ⊢
          linarith
        · change v 1 / w 1 * w 1 = v 1
          exact div_mul_cancel₀ (v 1) hw1

lemma range_psi : range psi = psiCircle := by
  ext ⟨u, v⟩
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rintro ⟨p, hp⟩
    rw [← hp]
    exact psi_mem_psiCircle p
  · rw [mem_psiCircle_iff] at hmem
    dsimp at hmem
    by_cases hv : v = 0
    · have hu : u = 0 := by nlinarith
      refine ⟨infty, ?_⟩
      simp [infty_def, hv, hu]
    · refine ⟨mk ℝ ![u, v] ((vec2_ne_zero_iff u v).2 (Or.inr hv)), ?_⟩
      rw [psi_mk, Prod.mk.injEq]
      have hsq : u ^ 2 + v ^ 2 = v := by linarith
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsq, div_self hv, one_mul, and_self]

/-- The map $\psi(x : y) = \frac{y}{x^2 + y^2}(x, y)$ defines a homeomorphism from $\mathbb{RP}^1$
onto the circle `psiCircle`. -/
noncomputable def psiHomeomorph : RP1 ≃ₜ psiCircle :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun p : RP1 ↦ (⟨psi p, psi_mem_psiCircle p⟩ : psiCircle))
      ⟨fun _ _ h ↦ psi_injective (congrArg Subtype.val h), fun ⟨q, hq⟩ ↦ by
        obtain ⟨p, hp⟩ := range_psi.symm ▸ hq
        exact ⟨p, Subtype.ext hp⟩⟩)
    (continuous_psi.subtype_mk psi_mem_psiCircle)

@[simp]
lemma psiHomeomorph_apply (p : RP1) : (psiHomeomorph p : ℝ × ℝ) = psi p := rfl

/-! ### Action of $\mathrm{GL}(2, \mathbb{R})$ on $\mathbb{RP}^1$ -/

/-- The affine parameterization $\iota_A : \mathbb{R} \to \mathbb{R}^2$,
$x \mapsto A \begin{pmatrix} x \\ 1 \end{pmatrix}$. -/
def iotaA (A : GL (Fin 2) ℝ) (x : ℝ) : Fin 2 → ℝ :=
  A.1 *ᵥ iota x

lemma iotaA_def (A : GL (Fin 2) ℝ) (x : ℝ) : iotaA A x = A.1 *ᵥ iota x := rfl

lemma mulVec_injective_of_gl (A : GL (Fin 2) ℝ) :
    Function.Injective (Matrix.toLin' (A : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro u v huv
  have h := congrArg (fun w ↦ A⁻¹.1 *ᵥ w) huv
  simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec] using h

lemma iotaA_ne_zero (A : GL (Fin 2) ℝ) (x : ℝ) : iotaA A x ≠ 0 := by
  intro h
  exact iota_ne_zero x (mulVec_injective_of_gl A (by simpa [iotaA_def] using h))

/-- The projective action $\mu_A : \mathbb{RP}^1 \simeq_t \mathbb{RP}^1$ sending
$(x : y)$ to $\pi(A (x, y)^T)$. -/
noncomputable def muA (A : GL (Fin 2) ℝ) : RP1 ≃ₜ RP1 where
  toFun := Projectivization.map (Matrix.toLin' A.1) (mulVec_injective_of_gl A)
  invFun := Projectivization.map (Matrix.toLin' A⁻¹.1) (mulVec_injective_of_gl A⁻¹)
  left_inv p := by
    induction p using Projectivization.ind with
    | h v hv =>
      simp [Projectivization.map_mk, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  right_inv p := by
    induction p using Projectivization.ind with
    | h v hv =>
      simp [Projectivization.map_mk, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  continuous_toFun :=
    Projectivization.continuous_map (mulVec_injective_of_gl A)
      (LinearMap.continuous_of_finiteDimensional _)
  continuous_invFun :=
    Projectivization.continuous_map (mulVec_injective_of_gl A⁻¹)
      (LinearMap.continuous_of_finiteDimensional _)

@[simp]
lemma muA_mk (A : GL (Fin 2) ℝ) (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    muA A (mk ℝ v hv) = mk ℝ (A.1 *ᵥ v) (by
      intro h
      exact hv (mulVec_injective_of_gl A (by simpa using h))) := rfl

@[simp]
lemma muA_one (p : RP1) : muA (1 : GL (Fin 2) ℝ) p = p := by
  induction p using Projectivization.ind with
  | h v hv => simp

@[simp]
lemma muA_mul (A B : GL (Fin 2) ℝ) (p : RP1) :
    muA (A * B) p = muA A (muA B p) := by
  induction p using Projectivization.ind with
  | h v hv =>
    simp [Matrix.mulVec_mulVec]

@[simp]
lemma muA_symm (A : GL (Fin 2) ℝ) : (muA A).symm = muA A⁻¹ := rfl

/-- The generalized affine embedding $\varphi_A = \pi \circ \iota_A = \mu_A \circ \varphi$. -/
noncomputable def phiA (A : GL (Fin 2) ℝ) (x : ℝ) : RP1 :=
  mk ℝ (iotaA A x) (iotaA_ne_zero A x)

lemma phiA_def (A : GL (Fin 2) ℝ) (x : ℝ) :
    phiA A x = mk ℝ (iotaA A x) (iotaA_ne_zero A x) := rfl

lemma phiA_eq_muA_comp_phi (A : GL (Fin 2) ℝ) (x : ℝ) :
    phiA A x = muA A (phi x) := by
  simp [phiA_def, iotaA_def, phi_def]

lemma continuous_phiA (A : GL (Fin 2) ℝ) : Continuous (phiA A) := by
  have h : phiA A = muA A ∘ phi := funext (phiA_eq_muA_comp_phi A)
  rw [h]
  exact (muA A).continuous.comp continuous_phi

/-- The range of $\varphi_A$ is the complement of the point at infinity $\mu_A(\infty)$
spanned by the first column of $A$. -/
lemma range_phiA (A : GL (Fin 2) ℝ) : range (phiA A) = {muA A infty}ᶜ := by
  have h : phiA A = muA A ∘ phi := funext (phiA_eq_muA_comp_phi A)
  rw [h, range_comp, range_phi, (muA A).image_compl, image_singleton]

lemma muA_infty_eq_first_col (A : GL (Fin 2) ℝ) :
    muA A infty = mk ℝ ![A.1 0 0, A.1 1 0] (by
      intro h0
      have hvec : A.1 *ᵥ (![1, 0] : Fin 2 → ℝ) = 0 := by
        ext i
        fin_cases i
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 0
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 1
      exact ((vec2_ne_zero_iff 1 0).2 (Or.inl one_ne_zero))
        (mulVec_injective_of_gl A (by simpa using hvec))) := by
  rw [infty_def, muA_mk]
  congr 1
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- For every $x \in \mathbb{R}$, $\varphi_A(x) \neq \mu_A(\infty)$. -/
lemma phiA_ne_muA_infty (A : GL (Fin 2) ℝ) (x : ℝ) : phiA A x ≠ muA A infty := by
  rw [← mem_compl_singleton_iff, ← range_phiA]
  exact mem_range_self x

/-- If $p \neq \mu_A(\infty)$, then $\mu_{A^{-1}}(p) \neq \infty$. -/
lemma muA_inv_ne_infty (A : GL (Fin 2) ℝ) {p : RP1} (hp : p ≠ muA A infty) :
    muA A⁻¹ p ≠ infty := by
  intro h
  apply hp
  have h1 := congrArg (muA A) h
  rwa [← muA_mul, mul_inv_cancel, muA_one] at h1

/-- The generalized inverse chart
$(\varphi_A)^{-1} : \mathbb{RP}^1 \setminus \{\mu_A(\infty)\} \to \mathbb{R}$, defined via
$\varphi^{-1} \circ \mu_{A^{-1}}$. -/
noncomputable def phiAInv (A : GL (Fin 2) ℝ) (p : {p : RP1 // p ≠ muA A infty}) : ℝ :=
  phiInv ⟨muA A⁻¹ p.1, muA_inv_ne_infty A p.2⟩

lemma phiAInv_def (A : GL (Fin 2) ℝ) (p : {p : RP1 // p ≠ muA A infty}) :
    phiAInv A p = phiInv ⟨muA A⁻¹ p.1, muA_inv_ne_infty A p.2⟩ := rfl

@[simp]
lemma phiAInv_phiA (A : GL (Fin 2) ℝ) (x : ℝ) :
    phiAInv A ⟨phiA A x, phiA_ne_muA_infty A x⟩ = x := by
  have hsub : (⟨muA A⁻¹ (phiA A x), muA_inv_ne_infty A (phiA_ne_muA_infty A x)⟩ :
      {p : RP1 // p ≠ infty}) = ⟨phi x, phi_ne_infty x⟩ := by
    ext
    simp [phiA_eq_muA_comp_phi, ← muA_mul]
  rw [phiAInv_def, hsub, phiInv_phi]

@[simp]
lemma phiA_phiAInv (A : GL (Fin 2) ℝ) (p : {p : RP1 // p ≠ muA A infty}) :
    phiA A (phiAInv A p) = p.1 := by
  rw [phiA_eq_muA_comp_phi, phiAInv_def, phi_phiInv, ← muA_mul, mul_inv_cancel, muA_one]

lemma continuous_phiAInv (A : GL (Fin 2) ℝ) : Continuous (phiAInv A) := by
  let g : {p : RP1 // p ≠ muA A infty} → {p : RP1 // p ≠ infty} :=
    fun p ↦ ⟨muA A⁻¹ p.1, muA_inv_ne_infty A p.2⟩
  have hg : Continuous g := ((muA A⁻¹).continuous.comp continuous_subtype_val).subtype_mk _
  exact continuous_phiInv.comp hg

/-- Homeomorphism identifying $\mathbb{R}$ with $\mathbb{RP}^1 \setminus \{\mu_A(\infty)\}$ via
$\varphi_A$. -/
noncomputable def phiAHomeomorph (A : GL (Fin 2) ℝ) : ℝ ≃ₜ {p : RP1 // p ≠ muA A infty} where
  toFun x := ⟨phiA A x, phiA_ne_muA_infty A x⟩
  invFun := phiAInv A
  left_inv := phiAInv_phiA A
  right_inv p := Subtype.ext (phiA_phiAInv A p)
  continuous_toFun := (continuous_phiA A).subtype_mk (phiA_ne_muA_infty A)
  continuous_invFun := continuous_phiAInv A

@[simp]
lemma phiAHomeomorph_apply (A : GL (Fin 2) ℝ) (x : ℝ) :
    (phiAHomeomorph A x : RP1) = phiA A x := rfl

@[simp]
lemma phiAHomeomorph_symm_apply (A : GL (Fin 2) ℝ) (p : {p : RP1 // p ≠ muA A infty}) :
    (phiAHomeomorph A).symm p = phiAInv A p := rfl

/-- On the overlap domain where $\varphi_A(x) \neq \mu_B(\infty)$, the chart transition
$(\varphi_B)^{-1} \circ \varphi_A$ is the Möbius fractional linear transformation determined by
$B^{-1} A$. -/
lemma phiAInv_phiA_eq_mobius (A B : GL (Fin 2) ℝ) (x : ℝ) (hx : phiA A x ≠ muA B infty) :
    (B⁻¹ * A).1 1 0 * x + (B⁻¹ * A).1 1 1 ≠ 0 ∧
      phiAInv B ⟨phiA A x, hx⟩ =
        ((B⁻¹ * A).1 0 0 * x + (B⁻¹ * A).1 0 1) /
          ((B⁻¹ * A).1 1 0 * x + (B⁻¹ * A).1 1 1) := by
  have hv : (B⁻¹ * A).1 *ᵥ iota x ≠ 0 := by
    intro h0
    apply iota_ne_zero x
    apply mulVec_injective_of_gl (B⁻¹ * A)
    simpa [Matrix.toLin'_apply] using h0
  have hmu : muA B⁻¹ (phiA A x) = mk ℝ ((B⁻¹ * A).1 *ᵥ iota x) hv := by
    rw [phiA_def, muA_mk]
    congr 1
    simp [iotaA_def, Matrix.mulVec_mulVec]
  have hrow0 : ((B⁻¹ * A).1 *ᵥ iota x) 0 = (B⁻¹ * A).1 0 0 * x + (B⁻¹ * A).1 0 1 := by
    simp [iota, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hrow1 : ((B⁻¹ * A).1 *ᵥ iota x) 1 = (B⁻¹ * A).1 1 0 * x + (B⁻¹ * A).1 1 1 := by
    simp [iota, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hne_infty : mk ℝ ((B⁻¹ * A).1 *ᵥ iota x) hv ≠ infty := by
    rw [← hmu]
    exact muA_inv_ne_infty B hx
  refine ⟨?_, ?_⟩
  · rw [← hrow1]
    rwa [ne_eq, eq_infty_iff_mk] at hne_infty
  · have hsub : (⟨muA B⁻¹ (phiA A x), muA_inv_ne_infty B hx⟩ : {p : RP1 // p ≠ infty}) =
        ⟨mk ℝ ((B⁻¹ * A).1 *ᵥ iota x) hv, hne_infty⟩ :=
      Subtype.ext hmu
    rw [phiAInv_def, hsub, phiInv_mk, hrow0, hrow1]

open Classical in
/-- For any $A, B \in \mathrm{GL}(2, \mathbb{R})$, the transition domain
$\{x \in \mathbb{R} \mid \varphi_A(x) \neq \mu_B(\infty)\}$ is open and the chart transition
$(\varphi_B)^{-1} \circ \varphi_A$ is real-analytic on it. -/
theorem analyticOnNhd_phiAInv_comp_phiA (A B : GL (Fin 2) ℝ) :
    IsOpen {x : ℝ | phiA A x ≠ muA B infty} ∧
      AnalyticOnNhd ℝ
        (fun x : ℝ ↦ if hx : phiA A x ≠ muA B infty then phiAInv B ⟨phiA A x, hx⟩ else 0)
        {x : ℝ | phiA A x ≠ muA B infty} := by
  have hopen : IsOpen {x : ℝ | phiA A x ≠ muA B infty} :=
    (continuous_phiA A).isOpen_preimage ({muA B infty}ᶜ) isOpen_compl_singleton
  refine ⟨hopen, fun x₀ hx₀ ↦ ?_⟩
  have hnum : AnalyticAt ℝ (fun x : ℝ ↦ (B⁻¹ * A).1 0 0 * x + (B⁻¹ * A).1 0 1) x₀ :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have hden : AnalyticAt ℝ (fun x : ℝ ↦ (B⁻¹ * A).1 1 0 * x + (B⁻¹ * A).1 1 1) x₀ :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have hrat : AnalyticAt ℝ
      (fun x : ℝ ↦ ((B⁻¹ * A).1 0 0 * x + (B⁻¹ * A).1 0 1) /
        ((B⁻¹ * A).1 1 0 * x + (B⁻¹ * A).1 1 1)) x₀ :=
    hnum.div hden (phiAInv_phiA_eq_mobius A B x₀ hx₀).1
  refine hrat.congr ?_
  filter_upwards [hopen.mem_nhds hx₀] with x hx
  split_ifs
  exact ((phiAInv_phiA_eq_mobius A B x hx).2).symm

end Papers.arxiv_2411_13300
