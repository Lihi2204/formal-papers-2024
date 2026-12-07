module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Kirchhoff, "A behavioural approach to
   port-controlled systems", arXiv:2406.01303, https://arxiv.org/abs/2406.01303v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2406_01303.Behaviours
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Interval

/-!
# Continuous Machines and Port-Controlled Systems

This module formalizes continuous machines, the nonlinear input-state-output control machine
$\mathfrak{B}_{f,g}$, the motivating planar mass-spring port-Hamiltonian derivation, the category
of continuous machines with its monomorphism characterization, constant interval sheaves, and the
behavioural definition of a port-controlled system with interface from Section 2 (Definition 2.9,
Example 2.10) and Section 3 (Sections 3.1--3.2, Figure 1, Definitions 3.1, 3.3, 3.5, Remark 3.2,
and Lemma 3.4) of Jonas Kirchhoff, *"A behavioural approach to port-controlled systems"*
(`arXiv:2406.01303v1`), building on `Papers.arxiv_2406_01303.Behaviours`, in Lean with standard
axioms.

## Main declarations

- `ContMachine`, `ContMachine.φA`, `ContMachine.φE`, `ContMachine.ofProjections`: continuous
  machines $(\mathfrak{B}, \mathfrak{E}, \mathfrak{A}, \varphi)$ over $\mathbf{Int}$.
- `ISOBehaviourSection`, `isoBehaviourSheaf`, `isoMachine`, `IsISOSolOnIcc`,
  `isoIntervalSolEquiv`: nonlinear input-state-output control machine and trajectory bijection.
- `massSpringJ2`, `massSpringQ2`, `massSpringEnergy`, `massSpringJ3`, `massSpringQ3`,
  `massSpring_portHamiltonian_of_extended`, `massSpring_extended_same_port_dynamics`: planar
  mass-spring motivation and port-Hamiltonian emergence with power balance.
- `ContMachineHom`, `ContMachine.swap`, `ContMachine.swapIso`, `ContMachine.mono_iff`,
  `ContMachine.IsSubsystem`: category of continuous machines, port-swap isomorphism, exact
  monomorphism characterization, and subsystems.
- `constSheaf`, `nonempty_constSheaf_iso_iff`, `IsPortControlledSystem`: constant interval
  sheaves and port-controlled systems with interface.

## Source correspondence

- Definition 2.9 (`Behavioural_arxiv.tex:242-244`): `ContMachine`, `ContMachine.φA`,
  `ContMachine.φE`, `ContMachine.ofProjections`.
- Example 2.10 (`Behavioural_arxiv.tex:246-273`): `ISOBehaviourSection`, `isoBehaviourSheaf`,
  `isoMachine`, `IsISOSolOnIcc`, `isoIntervalSolEquiv`.
- Section 3.1 and Figure 1 (`Behavioural_arxiv.tex:280-359`): `massSpringJ2`, `massSpringQ2`,
  `massSpringEnergy`, `massSpringJ3`, `massSpringQ3`, `massSpring_portHamiltonian_of_extended`,
  `massSpring_extended_same_port_dynamics`.
- Definition 3.1 and Remark 3.2 (`Behavioural_arxiv.tex:365-384`): `ContMachineHom`,
  `Category ContMachine`, `ContMachine.swap`, `ContMachine.swapIso`.
- Definition 3.3 (`Behavioural_arxiv.tex:388-390`): `ContMachine.mono_iff`,
  `ContMachine.IsSubsystem`.
- Lemma 3.4 (`Behavioural_arxiv.tex:394-399`): `constSheaf`, `nonempty_constSheaf_iso_iff`,
  `nonempty_constSheaf_iso_of_unique`.
- Definition 3.5 (`Behavioural_arxiv.tex:403-411`): `IsPortControlledSystem`.

## Formalization Notes

- **Example 2.10, line 256 (`arXiv:2406.01303v1`)**: The defining ODE condition in
  $\mathfrak{B}_{f,g}(\tau)$ prints $f(t - \tau, x(t), u(t))$ using the interval length $\tau$
  rather than the time-shift parameter $\vartheta$. Under literal $\tau$-shifting, restriction
  along `leftHom` fails to preserve solutions; this is repaired using `shiftTime` ($\vartheta$) in
  `ISOBehaviourSection` and witnessed by `iso_literal_tau_shift_not_invariant`.
- **Example 2.10, line 270 (`arXiv:2406.01303v1`)**: The map $\varphi : \mathfrak{B} \to
  \mathfrak{A} \times \mathfrak{E}$ is printed as $((g(\cdot - \vartheta, x, u), \vartheta),
  (u, \vartheta))$, placing the $\mathbb{R}^p$-valued output in the $\mathfrak{A}$
  ($\mathbb{R}^m$) slot and the $\mathbb{R}^m$-valued input in the $\mathfrak{E}$
  ($\mathbb{R}^p$) slot (contrary to line 263 and Remark 3.2). `isoMachine` repairs the order so
  that $\varphi_{\mathfrak{A}}$ selects $(u, \vartheta)$ and $\varphi_{\mathfrak{E}}$ selects
  $(g(\cdot - \vartheta, x, u), \vartheta)$ for arbitrary $m, p$.
- **Example 2.10, line 272 (`arXiv:2406.01303v1`)**: The correspondence sends a trajectory on
  $[t_0, t_1]$ to $(x(\cdot + t_0), u(\cdot + t_0), t_0)$ with shift parameter $+t_0$ instead of
  $-t_0$. `isoIntervalSolEquiv` repairs the shift parameter to $\vartheta = -t_0$.
- **Definition 3.1, line 374 (`arXiv:2406.01303v1`)**: In the second commutative diagram for
  swapped machine morphisms, the right-hand outgoing projections from $\mathfrak{B}'$ to
  $\mathfrak{A}'$ and $\mathfrak{E}'$ are still labelled $\varphi_{\mathfrak{E}'}$ and
  $\varphi_{\mathfrak{A}'}$ instead of $\varphi_{\mathfrak{A}'}$ and $\varphi_{\mathfrak{E}'}$.
  `ContMachineHom.swapped` enforces the well-typed squares $\beta \gg \varphi_{\mathfrak{A}'} =
  \varphi_{\mathfrak{E}} \gg \eta$ and $\beta \gg \varphi_{\mathfrak{E}'} =
  \varphi_{\mathfrak{A}} \gg \alpha$.
- **Lemma 3.4, lines 395 and 398 (`arXiv:2406.01303v1`)**: The statement claims that all constant
  continuous interval sheaves are isomorphic. Constant sheaves $\underline{X}$ and
  $\underline{Y}$ are isomorphic if and only if $X \simeq Y$ (`nonempty_constSheaf_iso_iff`),
  which holds for all singleton sets (`nonempty_constSheaf_iso_of_unique`) as required for the
  closed-system output sheaf $\mathfrak{O}$ in `IsPortControlledSystem`, but fails in general,
  as witnessed on `Fin 1` and `Fin 2` by `not_nonempty_constSheaf_iso_fin1_fin2`.
-/

public section

namespace Papers.arxiv_2406_01303

open CategoryTheory Opposite

/-! ### Continuous machines -/

/-- A continuous machine $(\mathfrak{B}, \mathfrak{E}, \mathfrak{A}, \varphi)$ consisting of
continuous interval sheaves $\mathfrak{B}, \mathfrak{E}, \mathfrak{A}$ together with a sheaf
morphism $\varphi : \mathfrak{B} \to \mathfrak{A} \times \mathfrak{E}$. -/
structure ContMachine where
  /-- Internal behaviour continuous interval sheaf $\mathfrak{B}$. -/
  B : ContIntervalSheaf
  /-- First port continuous interval sheaf $\mathfrak{E}$ (typically output). -/
  E : ContIntervalSheaf
  /-- Second port continuous interval sheaf $\mathfrak{A}$ (typically input). -/
  A : ContIntervalSheaf
  /-- Port reading morphism $\varphi : \mathfrak{B} \to \mathfrak{A} \times \mathfrak{E}$. -/
  φ : B ⟶ A.prod E

namespace ContMachine

/-- First port projection $\varphi_{\mathfrak{A}} : \mathfrak{B} \to \mathfrak{A}$ of a
continuous machine. -/
@[expose] def φA (M : ContMachine) : M.B ⟶ M.A :=
  M.φ ≫ ContIntervalSheaf.prodFst

/-- Second port projection $\varphi_{\mathfrak{E}} : \mathfrak{B} \to \mathfrak{E}$ of a
continuous machine. -/
@[expose] def φE (M : ContMachine) : M.B ⟶ M.E :=
  M.φ ≫ ContIntervalSheaf.prodSnd

/-- The reading morphism $\varphi$ of a continuous machine is the product pairing of
$\varphi_{\mathfrak{A}}$ and $\varphi_{\mathfrak{E}}$. -/
theorem φ_eq_prodLift (M : ContMachine) :
    M.φ = ContIntervalSheaf.prodLift M.φA M.φE := by
  apply ContIntervalSheaf.prod_hom_ext <;> simp [φA, φE]

/-- Construct a continuous machine from its three sheaves and the two component projections
$\varphi_{\mathfrak{A}} : \mathfrak{B} \to \mathfrak{A}$ and
$\varphi_{\mathfrak{E}} : \mathfrak{B} \to \mathfrak{E}$. -/
@[expose] def ofProjections (B E A : ContIntervalSheaf)
    (φA : B ⟶ A) (φE : B ⟶ E) : ContMachine where
  B := B
  E := E
  A := A
  φ := ContIntervalSheaf.prodLift φA φE

/-- Internal behaviour sheaf of `ofProjections`. -/
@[simp] theorem ofProjections_B (B E A : ContIntervalSheaf) (φA : B ⟶ A) (φE : B ⟶ E) :
    (ofProjections B E A φA φE).B = B := rfl

/-- First port sheaf of `ofProjections`. -/
@[simp] theorem ofProjections_E (B E A : ContIntervalSheaf) (φA : B ⟶ A) (φE : B ⟶ E) :
    (ofProjections B E A φA φE).E = E := rfl

/-- Second port sheaf of `ofProjections`. -/
@[simp] theorem ofProjections_A (B E A : ContIntervalSheaf) (φA : B ⟶ A) (φE : B ⟶ E) :
    (ofProjections B E A φA φE).A = A := rfl

/-- Combined port morphism of `ofProjections`. -/
theorem ofProjections_φ (B E A : ContIntervalSheaf) (φA : B ⟶ A) (φE : B ⟶ E) :
    (ofProjections B E A φA φE).φ = ContIntervalSheaf.prodLift φA φE := rfl

/-- First port projection of `ofProjections` recovers `φA`. -/
@[simp] theorem ofProjections_φA (B E A : ContIntervalSheaf) (φA : B ⟶ A) (φE : B ⟶ E) :
    (ofProjections B E A φA φE).φA = φA := by simp [ContMachine.φA, ofProjections]

/-- Second port projection of `ofProjections` recovers `φE`. -/
@[simp] theorem ofProjections_φE (B E A : ContIntervalSheaf) (φA : B ⟶ A) (φE : B ⟶ E) :
    (ofProjections B E A φA φE).φE = φE := by simp [ContMachine.φE, ofProjections]

end ContMachine

/-! ### Nonlinear input-state-output control machine -/

/-- Section of the input-state-output behaviour sheaf $\mathfrak{B}_{f,g}(\tau)$: a triple
$(x, u, \vartheta)$ where $x \in \mathcal{C}^1([0, \tau], \mathbb{R}^n)$ and
$u \in \mathcal{C}([0, \tau], \mathbb{R}^m)$ satisfy $\dot{x}(t) = f(t - \vartheta, x(t), u(t))$
for all $t \in [0, \tau]$. -/
@[ext]
structure ISOBehaviourSection (n m : ℕ)
    (f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)) (τ : ContInterval) where
  /-- State trajectory $x : [0, \tau] \to \mathbb{R}^n$. -/
  state : Set.Icc (0 : ℝ) τ.val → (Fin n → ℝ)
  /-- Continuous input control curve $u \in \mathcal{C}([0, \tau], \mathbb{R}^m)$. -/
  control : ContCurve m τ
  /-- Time-reference shift parameter $\vartheta \in \mathbb{R}$. -/
  shiftTime : ℝ
  /-- Proof that `state` extends to a $C^1$ solution of
  $\dot{x}(t) = f(t - \vartheta, x(t), u(t))$ on $[0, \tau]$. -/
  isSol : IsC1TimeVaryingODESol n τ (fun q ↦ f (q.1.1 - shiftTime, q.2, control q.1)) state

namespace ISOBehaviourSection

/-- Pointwise extensionality for `ISOBehaviourSection`. -/
theorem ext_apply {n m : ℕ} {f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {τ : ContInterval} {p q : ISOBehaviourSection n m f τ}
    (hx : ∀ t : Set.Icc (0 : ℝ) τ.val, p.state t = q.state t)
    (hu : p.control = q.control) (hϑ : p.shiftTime = q.shiftTime) : p = q :=
  ISOBehaviourSection.ext (funext hx) hu hϑ

/-- Restriction of an `ISOBehaviourSection` along a morphism $s : \tau_0 \to \tau_1$ in
$\mathbf{Int}$. -/
@[expose] def shift {n m : ℕ} {f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁) (p : ISOBehaviourSection n m f τ₁) :
    ISOBehaviourSection n m f τ₀ where
  state t := p.state ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩
  control := p.control.shift s
  shiftTime := p.shiftTime - s.offset
  isSol := by
    obtain ⟨ε, hε, xExt, hC1, heq, hderiv⟩ := p.isSol.shift s
    refine ⟨ε, hε, xExt, hC1, heq, fun t ↦ ?_⟩
    have harg : t.1 - (p.shiftTime - s.offset) = t.1 + s.offset - p.shiftTime := by ring
    change HasDerivAt xExt
      (f (t.1 - (p.shiftTime - s.offset), p.state ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩,
        p.control ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩)) t.1
    rw [harg]
    exact hderiv t

/-- Evaluation of `ISOBehaviourSection.shift` on the state trajectory. -/
@[simp] theorem shift_state {n m : ℕ} {f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁) (p : ISOBehaviourSection n m f τ₁)
    (t : Set.Icc (0 : ℝ) τ₀.val) :
    (p.shift s).state t = p.state ⟨t.1 + s.offset, s.add_offset_mem_Icc t.2⟩ := rfl

/-- Evaluation of `ISOBehaviourSection.shift` on the control curve. -/
@[simp] theorem shift_control {n m : ℕ} {f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁) (p : ISOBehaviourSection n m f τ₁) :
    (p.shift s).control = p.control.shift s := rfl

/-- Evaluation of `ISOBehaviourSection.shift` on the shift-time parameter. -/
@[simp] theorem shift_shiftTime {n m : ℕ} {f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁) (p : ISOBehaviourSection n m f τ₁) :
    (p.shift s).shiftTime = p.shiftTime - s.offset := rfl

/-- Shifting an `ISOBehaviourSection` along the identity morphism leaves it unchanged. -/
@[simp] theorem shift_id {n m : ℕ} {f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {τ : ContInterval} (p : ISOBehaviourSection n m f τ) : p.shift (𝟙 τ) = p :=
  ext_apply (fun t ↦ congr_arg p.state (Subtype.ext (add_zero t.1)))
    (p.control.shift_id) (sub_zero p.shiftTime)

/-- Shifting an `ISOBehaviourSection` along a composite morphism acts contravariantly. -/
@[simp] theorem shift_comp {n m : ℕ} {f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {τ₂ τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁) (t : τ₁ ⟶ τ₂)
    (p : ISOBehaviourSection n m f τ₂) :
    p.shift (s ≫ t) = (p.shift t).shift s :=
  ext_apply (fun r ↦ congr_arg p.state (Subtype.ext (add_assoc r.1 s.offset t.offset).symm))
    (p.control.shift_comp s t)
    (by change p.shiftTime - (s.offset + t.offset) = p.shiftTime - t.offset - s.offset; ring)

end ISOBehaviourSection

/-- Continuous interval sheaf $\mathfrak{B}_{f,g}$ of solutions $(x, u, \vartheta)$ to the
controlled differential equation $\dot{x}(t) = f(t - \vartheta, x(t), u(t))$ with $C^1$ state
and continuous control. -/
@[expose] def isoBehaviourSheaf (n m : ℕ)
    (f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)) (hf : Continuous f) :
    ContIntervalSheaf where
  presheaf :=
    { obj := fun A ↦ ISOBehaviourSection n m f A.unop
      map := fun s ↦ TypeCat.ofHom (ISOBehaviourSection.shift s.unop)
      map_id := by intro A; apply TypeCat.homEquiv.injective; funext p; exact p.shift_id
      map_comp := by
        intro A B C s₁ s₂; apply TypeCat.homEquiv.injective; funext p
        exact p.shift_comp s₂.unop s₁.unop }
  isSheaf :=
    { locality := fun t τ h x y hleft hright ↦ by
        have hϑ : x.shiftTime = y.shiftTime := by
          simpa using congr_arg (fun p : ISOBehaviourSection n m f τ ↦ p.shiftTime) hleft
        have hu : x.control = y.control :=
          (contCurveSheaf m).isSheaf.locality t τ h x.control y.control
            (congr_arg (fun p : ISOBehaviourSection n m f τ ↦ p.control) hleft)
            (congr_arg (fun p : ISOBehaviourSection n m f (subInterval t τ h) ↦ p.control)
              hright)
        refine ISOBehaviourSection.ext_apply (fun s ↦ ?_) hu hϑ
        rcases le_total s.1 τ.val with hs | hs
        · simpa using congr_arg
            (fun p : ISOBehaviourSection n m f τ ↦ p.state ⟨s.1, s.2.1, hs⟩) hleft
        · have hs_sub : s.1 - τ.val ∈ Set.Icc (0 : ℝ) (subInterval t τ h).val :=
            ⟨sub_nonneg.mpr hs, by simp [subInterval_val, s.2.2]⟩
          have hval := congr_arg (fun p : ISOBehaviourSection n m f (subInterval t τ h) ↦
            p.state ⟨s.1 - τ.val, hs_sub⟩) hright
          change x.state ⟨s.1 - τ.val + τ.val, _⟩ = y.state ⟨s.1 - τ.val + τ.val, _⟩ at hval
          have hsub_add : (⟨s.1 - τ.val + τ.val,
              (rightHom τ t h).add_offset_mem_Icc hs_sub⟩ : Set.Icc (0 : ℝ) t.val) = s :=
            Subtype.ext (sub_add_cancel s.1 τ.val)
          rwa [hsub_add] at hval
      gluing := fun t τ h x₁ x₂ hcompat ↦ by
        have hϑ : x₂.shiftTime = x₁.shiftTime - τ.val := by
          simpa using congr_arg
            (fun p : ISOBehaviourSection n m f zeroInterval ↦ p.shiftTime) hcompat
        have hL : (⟨0 + 0, (startPtHom (subInterval t τ h)).add_offset_mem_Icc
            ⟨le_refl 0, le_refl 0⟩⟩ : Set.Icc (0 : ℝ) (subInterval t τ h).val) =
            ⟨0, le_refl 0, (subInterval t τ h).nonneg⟩ := Subtype.ext (add_zero 0)
        have hR : (⟨0 + τ.val, (endPtHom τ).add_offset_mem_Icc ⟨le_refl 0, le_refl 0⟩⟩ :
            Set.Icc (0 : ℝ) τ.val) = ⟨τ.val, τ.nonneg, le_refl τ.val⟩ :=
          Subtype.ext (zero_add τ.val)
        have hmatch_u : x₂.control ⟨0, le_refl 0, (subInterval t τ h).nonneg⟩ =
            x₁.control ⟨τ.val, τ.nonneg, le_refl τ.val⟩ := by
          have hval := congr_arg (fun p : ISOBehaviourSection n m f zeroInterval ↦
            p.control ⟨0, le_refl 0, le_refl 0⟩) hcompat
          change x₂.control ⟨0 + 0, _⟩ = x₁.control ⟨0 + τ.val, _⟩ at hval
          rwa [hL, hR] at hval
        have hmatch_x : x₂.state ⟨0, le_refl 0, (subInterval t τ h).nonneg⟩ =
            x₁.state ⟨τ.val, τ.nonneg, le_refl τ.val⟩ := by
          have hval := congr_arg (fun p : ISOBehaviourSection n m f zeroInterval ↦
            p.state ⟨0, le_refl 0, le_refl 0⟩) hcompat
          change x₂.state ⟨0 + 0, _⟩ = x₁.state ⟨0 + τ.val, _⟩ at hval
          rwa [hL, hR] at hval
        obtain ⟨u₀, hu_left, hu_right⟩ :=
          exists_glued_continuous_curve t τ h x₁.control x₂.control hmatch_u
        let F : Set.Icc (0 : ℝ) t.val × (Fin n → ℝ) → (Fin n → ℝ) :=
          fun q ↦ f (q.1.1 - x₁.shiftTime, q.2, u₀ q.1)
        have hF : Continuous F :=
          hf.comp (((continuous_subtype_val.comp continuous_fst).sub continuous_const).prodMk
            (continuous_snd.prodMk (u₀.continuous_toFun.comp continuous_fst)))
        have hx₁' : IsC1TimeVaryingODESol n τ
            (fun q ↦ F (⟨q.1.1, q.1.2.1, q.1.2.2.trans h⟩, q.2)) x₁.state := by
          have heqF : (fun q : Set.Icc (0 : ℝ) τ.val × (Fin n → ℝ) ↦
              f (q.1.1 - x₁.shiftTime, q.2, x₁.control q.1)) =
              fun q ↦ F (⟨q.1.1, q.1.2.1, q.1.2.2.trans h⟩, q.2) := by
            funext q; dsimp [F]
            have huc : u₀ ⟨q.1.1, q.1.2.1, q.1.2.2.trans h⟩ = x₁.control q.1 := by
              simpa [ContCurve.shift_apply] using
                congr_arg (fun c : ContCurve m τ ↦ c q.1) hu_left
            rw [huc]
          exact heqF ▸ x₁.isSol
        have hx₂' : IsC1TimeVaryingODESol n (subInterval t τ h)
            (fun q ↦ F (⟨q.1.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc q.1.2⟩, q.2))
            x₂.state := by
          have heqF : (fun q : Set.Icc (0 : ℝ) (subInterval t τ h).val × (Fin n → ℝ) ↦
              f (q.1.1 - x₂.shiftTime, q.2, x₂.control q.1)) =
              fun q ↦ F (⟨q.1.1 + τ.val,
                (rightHom τ t h).add_offset_mem_Icc q.1.2⟩, q.2) := by
            funext q; dsimp [F]
            have huc : u₀ ⟨q.1.1 + τ.val, (rightHom τ t h).add_offset_mem_Icc q.1.2⟩ =
                x₂.control q.1 := by
              simpa [ContCurve.shift_apply] using
                congr_arg (fun c : ContCurve m (subInterval t τ h) ↦ c q.1) hu_right
            rw [huc, hϑ]; exact congr_arg f (Prod.ext (by ring) rfl)
          exact heqF ▸ x₂.isSol
        obtain ⟨x₀, hx₀, hx_left, hx_right⟩ :=
          gluing_c1_ode_with_target t τ h F hF x₁.state x₂.state hx₁' hx₂' hmatch_x
        exact ⟨⟨x₀, u₀, x₁.shiftTime, hx₀⟩,
          ISOBehaviourSection.ext_apply hx_left hu_left (sub_zero x₁.shiftTime),
          ISOBehaviourSection.ext_apply hx_right hu_right hϑ.symm⟩ }

/-- Object sections of `isoBehaviourSheaf n m f hf` over $\tau$. -/
theorem isoBehaviourSheaf_obj (n m : ℕ) (f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (hf : Continuous f) (τ : ContInterval) :
    (isoBehaviourSheaf n m f hf).presheaf.obj (op τ) = ISOBehaviourSection n m f τ := rfl

/-- Restriction maps of `isoBehaviourSheaf n m f hf` act by `ISOBehaviourSection.shift`. -/
@[simp] theorem isoBehaviourSheaf_map_apply (n m : ℕ)
    (f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)) (hf : Continuous f)
    {τ₁ τ₀ : ContInterval} (s : τ₀ ⟶ τ₁) (p : ISOBehaviourSection n m f τ₁) :
    (isoBehaviourSheaf n m f hf).presheaf.map s.op p = p.shift s := rfl

/-- Output curve of an ISO behaviour section evaluated through a continuous output map $g$. -/
@[expose] def isoOutputCurve {n m p : ℕ} {f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    (g : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin p → ℝ)) (hg : Continuous g)
    {τ : ContInterval} (s : ISOBehaviourSection n m f τ) : ContCurve p τ where
  toFun t := g (t.1 - s.shiftTime, s.state t, s.control t)
  continuous_toFun := hg.comp ((continuous_subtype_val.sub continuous_const).prodMk
    (s.isSol.isC1CurveOn.continuous.prodMk s.control.continuous_toFun))

/-- The nonlinear input-state-output control machine $(\mathfrak{B}_{f,g}, \mathfrak{E},
\mathfrak{A}, \varphi)$ associated with continuous vector field $f$ and output map $g$, with
input projection $\varphi_{\mathfrak{A}}(x, u, \vartheta) = (u, \vartheta)$ and output
projection $\varphi_{\mathfrak{E}}(x, u, \vartheta) = (g(\cdot - \vartheta, x, u),
\vartheta)$. -/
@[expose] def isoMachine (n m p : ℕ)
    (f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin p → ℝ))
    (hf : Continuous f) (hg : Continuous g) : ContMachine :=
  ContMachine.ofProjections (isoBehaviourSheaf n m f hf)
    (contCurveShiftSheaf p) (contCurveShiftSheaf m)
    { natTrans :=
        { app := fun _ ↦ TypeCat.ofHom fun s ↦ (s.control, s.shiftTime)
          naturality := fun {X Y} r ↦ by
            ext (s : ISOBehaviourSection n m f X.unop)
            change ((s.shift r.unop).control, (s.shift r.unop).shiftTime) =
              (s.control.shift r.unop, s.shiftTime - r.unop.offset)
            rfl } }
    { natTrans :=
        { app := fun _ ↦ TypeCat.ofHom fun s ↦ (isoOutputCurve g hg s, s.shiftTime)
          naturality := fun {X Y} r ↦ by
            ext (s : ISOBehaviourSection n m f X.unop)
            change (isoOutputCurve g hg (s.shift r.unop), (s.shift r.unop).shiftTime) =
              ((isoOutputCurve g hg s).shift r.unop, s.shiftTime - r.unop.offset)
            refine Prod.ext (ContCurve.ext_apply fun t ↦ ?_) rfl
            change g (t.1 - (s.shiftTime - r.unop.offset),
                s.state ⟨t.1 + r.unop.offset, r.unop.add_offset_mem_Icc t.2⟩,
                s.control ⟨t.1 + r.unop.offset, r.unop.add_offset_mem_Icc t.2⟩) =
              g ((t.1 + r.unop.offset) - s.shiftTime,
                s.state ⟨t.1 + r.unop.offset, r.unop.add_offset_mem_Icc t.2⟩,
                s.control ⟨t.1 + r.unop.offset, r.unop.add_offset_mem_Icc t.2⟩)
            exact congr_arg g (Prod.ext (by ring) rfl) } }

/-- Behaviour sheaf of `isoMachine`. -/
theorem isoMachine_B (n m p : ℕ) (f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin p → ℝ)) (hf : Continuous f) (hg : Continuous g) :
    (isoMachine n m p f g hf hg).B = isoBehaviourSheaf n m f hf := rfl

/-- Output port sheaf of `isoMachine`. -/
theorem isoMachine_E (n m p : ℕ) (f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin p → ℝ)) (hf : Continuous f) (hg : Continuous g) :
    (isoMachine n m p f g hf hg).E = contCurveShiftSheaf p := rfl

/-- Input port sheaf of `isoMachine`. -/
theorem isoMachine_A (n m p : ℕ) (f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin p → ℝ)) (hf : Continuous f) (hg : Continuous g) :
    (isoMachine n m p f g hf hg).A = contCurveShiftSheaf m := rfl

/-- Input projection of `isoMachine` evaluated on a section. -/
@[simp] theorem isoMachine_φA_app (n m p : ℕ)
    (f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin p → ℝ))
    (hf : Continuous f) (hg : Continuous g) (τ : ContInterval)
    (s : ISOBehaviourSection n m f τ) :
    (isoMachine n m p f g hf hg).φA.app (op τ) s = (s.control, s.shiftTime) := rfl

/-- Output projection of `isoMachine` evaluated on a section. -/
@[simp] theorem isoMachine_φE_app (n m p : ℕ)
    (f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin p → ℝ))
    (hf : Continuous f) (hg : Continuous g) (τ : ContInterval)
    (s : ISOBehaviourSection n m f τ) :
    (isoMachine n m p f g hf hg).φE.app (op τ) s =
      (⟨fun t ↦ g (t.1 - s.shiftTime, s.state t, s.control t),
        (isoOutputCurve g hg s).continuous_toFun⟩, s.shiftTime) := rfl

/-- Predicate that a triple $(x, u, y)$ on $[t_0, t_1]$ solves the nonlinear input-state-output
system $\dot{x}(t) = f(t, x(t), u(t))$, $y(t) = g(t, x(t), u(t))$, where $x$ extends to a $C^1$
curve on an open neighborhood $(t_0 - \varepsilon, t_1 + \varepsilon)$ and $u, y$ are continuous
on $[t_0, t_1]$. -/
@[expose] def IsISOSolOnIcc (n m p : ℕ)
    (f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin p → ℝ))
    (t₀ t₁ : ℝ)
    (x : Set.Icc t₀ t₁ → (Fin n → ℝ))
    (u : Set.Icc t₀ t₁ → (Fin m → ℝ))
    (y : Set.Icc t₀ t₁ → (Fin p → ℝ)) : Prop :=
  (∃ (ε : ℝ) (_ : 0 < ε) (xExt : ℝ → (Fin n → ℝ)),
    ContDiffOn ℝ 1 xExt (Set.Ioo (t₀ - ε) (t₁ + ε)) ∧
    (∀ t : Set.Icc t₀ t₁, xExt t.1 = x t) ∧
    ∀ t : Set.Icc t₀ t₁, HasDerivAt xExt (f (t.1, x t, u t)) t.1) ∧
  Continuous u ∧ Continuous y ∧
  ∀ t : Set.Icc t₀ t₁, y t = g (t.1, x t, u t)

/-- Definitional unfolding of `IsISOSolOnIcc`. -/
theorem IsISOSolOnIcc_def (n m p : ℕ)
    (f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin p → ℝ))
    (t₀ t₁ : ℝ)
    (x : Set.Icc t₀ t₁ → (Fin n → ℝ))
    (u : Set.Icc t₀ t₁ → (Fin m → ℝ))
    (y : Set.Icc t₀ t₁ → (Fin p → ℝ)) :
    IsISOSolOnIcc n m p f g t₀ t₁ x u y ↔
      (∃ (ε : ℝ) (_ : 0 < ε) (xExt : ℝ → (Fin n → ℝ)),
        ContDiffOn ℝ 1 xExt (Set.Ioo (t₀ - ε) (t₁ + ε)) ∧
        (∀ t : Set.Icc t₀ t₁, xExt t.1 = x t) ∧
        ∀ t : Set.Icc t₀ t₁, HasDerivAt xExt (f (t.1, x t, u t)) t.1) ∧
      Continuous u ∧ Continuous y ∧
      ∀ t : Set.Icc t₀ t₁, y t = g (t.1, x t, u t) := Iff.rfl

/-- Bijection between solutions $(x, u, y)$ of the nonlinear input-state-output system on
$[t_0, t_1]$ ($t_0 \le t_1$) and sections of `ISOBehaviourSection` of length $t_1 - t_0$ with
shift parameter $\vartheta = -t_0$. -/
@[expose] def isoIntervalSolEquiv (n m p : ℕ)
    (f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin p → ℝ))
    (hg : Continuous g) {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) :
    { q : (Set.Icc t₀ t₁ → (Fin n → ℝ)) × (Set.Icc t₀ t₁ → (Fin m → ℝ)) ×
        (Set.Icc t₀ t₁ → (Fin p → ℝ)) //
      IsISOSolOnIcc n m p f g t₀ t₁ q.1 q.2.1 q.2.2 } ≃
      { s : ISOBehaviourSection n m f ⟨t₁ - t₀, sub_nonneg.mpr h⟩ // s.shiftTime = -t₀ } where
  toFun q :=
    let x := q.1.1
    let u := q.1.2.1
    have hsol := q.2.1
    have hu_cont := q.2.2.1
    have hshift_mem : ∀ s : Set.Icc (0 : ℝ) (t₁ - t₀), s.1 + t₀ ∈ Set.Icc t₀ t₁ :=
      fun s ↦ ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
    let shiftIdx : Set.Icc (0 : ℝ) (t₁ - t₀) → Set.Icc t₀ t₁ := fun s ↦ ⟨s.1 + t₀, hshift_mem s⟩
    have hshift_cont : Continuous shiftIdx :=
      Continuous.subtype_mk (continuous_subtype_val.add continuous_const) hshift_mem
    let s₀ : ISOBehaviourSection n m f ⟨t₁ - t₀, sub_nonneg.mpr h⟩ :=
      { state := fun s ↦ x (shiftIdx s)
        control := ⟨fun s ↦ u (shiftIdx s), hu_cont.comp hshift_cont⟩
        shiftTime := -t₀
        isSol := by
          obtain ⟨ε, hε, xExt, hC1, heq, hderiv⟩ := hsol
          refine ⟨ε, hε, fun r ↦ xExt (r + t₀),
            hC1.comp (contDiff_id.add contDiff_const).contDiffOn
              (fun _ hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩),
            fun s ↦ heq (shiftIdx s), fun s ↦ ?_⟩
          simpa [sub_neg_eq_add, shiftIdx] using (hderiv (shiftIdx s)).comp_add_const s.1 t₀ }
    ⟨s₀, rfl⟩
  invFun s :=
    let s₀ := s.1
    have hϑ : s₀.shiftTime = -t₀ := s.2
    have hunshift_mem : ∀ t : Set.Icc t₀ t₁, t.1 - t₀ ∈ Set.Icc (0 : ℝ) (t₁ - t₀) :=
      fun t ↦ ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    let unshiftIdx : Set.Icc t₀ t₁ → Set.Icc (0 : ℝ) (t₁ - t₀) :=
      fun t ↦ ⟨t.1 - t₀, hunshift_mem t⟩
    have hunshift_cont : Continuous unshiftIdx :=
      Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) hunshift_mem
    let x : Set.Icc t₀ t₁ → (Fin n → ℝ) := fun t ↦ s₀.state (unshiftIdx t)
    let u : Set.Icc t₀ t₁ → (Fin m → ℝ) := fun t ↦ s₀.control (unshiftIdx t)
    let y : Set.Icc t₀ t₁ → (Fin p → ℝ) := fun t ↦ g (t.1, x t, u t)
    have hx_cont : Continuous x := s₀.isSol.isC1CurveOn.continuous.comp hunshift_cont
    have hu_cont : Continuous u := s₀.control.continuous_toFun.comp hunshift_cont
    ⟨(x, u, y), by
      refine ⟨?_, hu_cont, hg.comp (continuous_subtype_val.prodMk (hx_cont.prodMk hu_cont)),
        fun _ ↦ rfl⟩
      obtain ⟨ε, hε, yExt, hC1, heq, hderiv⟩ := s₀.isSol
      refine ⟨ε, hε, fun r ↦ yExt (r - t₀),
        hC1.comp (contDiff_id.sub contDiff_const).contDiffOn
          (fun _ hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩),
        fun t ↦ heq (unshiftIdx t), fun t ↦ ?_⟩
      have hd := (hderiv (unshiftIdx t)).comp_sub_const t.1 t₀
      dsimp only at hd
      have ht_eq : (unshiftIdx t).1 - s₀.shiftTime = t.1 := by dsimp [unshiftIdx]; rw [hϑ]; ring
      rwa [ht_eq] at hd⟩
  left_inv q := by
    obtain ⟨⟨x, u, y⟩, hsol⟩ := q
    refine Subtype.ext (Prod.ext (funext fun t ↦ congr_arg x (Subtype.ext (sub_add_cancel t.1 t₀)))
      (Prod.ext (funext fun t ↦ congr_arg u (Subtype.ext (sub_add_cancel t.1 t₀)))
        (funext fun t ↦ ?_)))
    have hx_eq : x ⟨t.1 - t₀ + t₀, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ = x t :=
      congr_arg x (Subtype.ext (sub_add_cancel t.1 t₀))
    have hu_eq : u ⟨t.1 - t₀ + t₀, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ = u t :=
      congr_arg u (Subtype.ext (sub_add_cancel t.1 t₀))
    change g (t.1, x ⟨t.1 - t₀ + t₀, _⟩, u ⟨t.1 - t₀ + t₀, _⟩) = y t
    rw [hx_eq, hu_eq, ← hsol.2.2.2 t]
  right_inv s := Subtype.ext <| ISOBehaviourSection.ext_apply
    (fun r ↦ congr_arg s.1.state (Subtype.ext (add_sub_cancel_right r.1 t₀)))
    (ContCurve.ext_apply fun r ↦ congr_arg s.1.control (Subtype.ext (add_sub_cancel_right r.1 t₀)))
    s.2.symm

/-- Action of `isoIntervalSolEquiv` on the state component. -/
@[simp] theorem isoIntervalSolEquiv_apply_state (n m p : ℕ)
    (f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin p → ℝ))
    (hg : Continuous g) {t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    (q : { q : (Set.Icc t₀ t₁ → (Fin n → ℝ)) × (Set.Icc t₀ t₁ → (Fin m → ℝ)) ×
        (Set.Icc t₀ t₁ → (Fin p → ℝ)) // IsISOSolOnIcc n m p f g t₀ t₁ q.1 q.2.1 q.2.2 })
    (s : Set.Icc (0 : ℝ) (t₁ - t₀)) :
    (isoIntervalSolEquiv n m p f g hg h q).1.state s =
      q.1.1 ⟨s.1 + t₀, by linarith [s.2.1], by linarith [s.2.2]⟩ := rfl

/-- Action of `isoIntervalSolEquiv` on the control component. -/
@[simp] theorem isoIntervalSolEquiv_apply_control (n m p : ℕ)
    (f : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → (Fin p → ℝ))
    (hg : Continuous g) {t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    (q : { q : (Set.Icc t₀ t₁ → (Fin n → ℝ)) × (Set.Icc t₀ t₁ → (Fin m → ℝ)) ×
        (Set.Icc t₀ t₁ → (Fin p → ℝ)) // IsISOSolOnIcc n m p f g t₀ t₁ q.1 q.2.1 q.2.2 })
    (s : Set.Icc (0 : ℝ) (t₁ - t₀)) :
    (isoIntervalSolEquiv n m p f g hg h q).1.control s =
      q.1.2.1 ⟨s.1 + t₀, by linarith [s.2.1], by linarith [s.2.2]⟩ := rfl

/-- Counterexample witnessing that replacing $\vartheta$ with interval length $\tau$ in
$\dot{x}(t) = f(t - \tau, x(t), u(t))$ fails to be preserved under restriction along `leftHom`.
For $f(t, x, u) = t$, $t_1 = 2$, $t_0 = 1$, and $u = 0$, the curve $x(t) = (t - 2)^2 / 2$ solves
$\dot{x}(t) = t - 2$ on $[0, 2]$, whereas its restriction to $[0, 1]$ does not solve
$\dot{x}(t) = t - 1$. -/
theorem iso_literal_tau_shift_not_invariant :
    let f : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun q _ ↦ q.1
    let t₁ : ContInterval := ⟨2, by norm_num⟩
    let t₀ : ContInterval := ⟨1, zero_le_one⟩
    let h : t₀.val ≤ t₁.val := by norm_num
    let u₁ : ContCurve 1 t₁ := 0
    ∃ x : Set.Icc (0 : ℝ) t₁.val → (Fin 1 → ℝ),
      IsC1TimeVaryingODESol 1 t₁ (fun q ↦ f (q.1.1 - t₁.val, q.2, u₁ q.1)) x ∧
      ¬ IsC1TimeVaryingODESol 1 t₀
          (fun q ↦ f (q.1.1 - t₀.val, q.2, (u₁.shift (leftHom t₀ t₁ h)) q.1))
          (fun s ↦ x ⟨s.1 + (leftHom t₀ t₁ h).offset,
            (leftHom t₀ t₁ h).add_offset_mem_Icc s.2⟩) := by
  intro f t₁ t₀ h u₁
  let x : Set.Icc (0 : ℝ) t₁.val → (Fin 1 → ℝ) := fun t _ ↦ (t.1 - 2) ^ 2 / 2
  refine ⟨x, ?_, ?_⟩
  · refine ⟨1, zero_lt_one, fun r _ ↦ (r - 2) ^ 2 / 2, ?_, fun _ ↦ rfl, fun s ↦ ?_⟩
    · refine (contDiff_pi.mpr fun _ ↦ ?_).contDiffOn
      exact ((contDiff_id.sub contDiff_const).pow 2).div_const 2
    · refine hasDerivAt_pi.mpr fun _ ↦ ?_
      have hsub : HasDerivAt (fun r : ℝ ↦ r - 2) 1 s.1 := by
        simpa using (hasDerivAt_id s.1).sub_const 2
      have hd : HasDerivAt (fun r : ℝ ↦ (r - 2) ^ 2 / 2) ((2 * (s.1 - 2) ^ 1 * 1) / 2) s.1 :=
        (hsub.pow 2).div_const 2
      have heq : (2 * (s.1 - 2) ^ 1 * 1) / 2 = s.1 - t₁.val := by dsimp [t₁]; ring
      simpa [f, heq] using hd
  · rintro ⟨ε, _, yExt, _, hyEq, hyDeriv⟩
    have ht₀_pos : 0 < t₀.val := by norm_num [t₀]
    let xExt : ℝ → (Fin 1 → ℝ) := fun r _ ↦ (r - 2) ^ 2 / 2
    have hxEq : ∀ s : Set.Icc (0 : ℝ) t₀.val,
        xExt s.1 = x ⟨s.1 + (leftHom t₀ t₁ h).offset,
          (leftHom t₀ t₁ h).add_offset_mem_Icc s.2⟩ := fun s ↦ by ext i; simp [xExt, x]
    let s₀ : Set.Icc (0 : ℝ) t₀.val := ⟨0, le_refl 0, t₀.nonneg⟩
    have hxDeriv0 : HasDerivAt xExt (fun _ ↦ -2) s₀.1 := by
      refine hasDerivAt_pi.mpr fun _ ↦ ?_
      have hsub : HasDerivAt (fun r : ℝ ↦ r - 2) 1 (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).sub_const 2
      convert ((hsub.pow 2).div_const 2) using 1
      norm_num
    have heq_v := (hasDerivWithinAt_Icc_unique_of_pos ht₀_pos hyEq hxEq (hyDeriv s₀) hxDeriv0).1
    have h0 := congr_fun heq_v 0
    dsimp [f, s₀, t₀] at h0; norm_num at h0

/-! ### Planar mass-spring motivation and port-Hamiltonian emergence -/

section MassSpring

open Matrix

/-- Skew-symmetric interconnection matrix $J_2 = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$
of the closed planar mass-spring system. -/
@[expose] noncomputable def massSpringJ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-1, 0]]

/-- Energy Hessian matrix $Q_2(k, m) = \mathrm{diag}(k, m^{-1})$ of the closed planar
mass-spring system with spring constant $k$ and point mass $m$. -/
@[expose] noncomputable def massSpringQ2 (k m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![k, m⁻¹]

/-- Total mechanical energy $H(x, p) = \frac{k}{2} x^2 + \frac{p^2}{2m}$ of the closed planar
mass-spring system. -/
@[expose] noncomputable def massSpringEnergy (k m : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  (k / 2) * (z 0) ^ 2 + (z 1) ^ 2 / (2 * m)

/-- Definitional unfolding of `massSpringEnergy`. -/
theorem massSpringEnergy_def (k m : ℝ) (z : Fin 2 → ℝ) :
    massSpringEnergy k m z = (k / 2) * (z 0) ^ 2 + (z 1) ^ 2 / (2 * m) := rfl

/-- Extended skew-symmetric interconnection matrix
$J_3 = \begin{bmatrix} 0 & 1 & 0 \\ -1 & 0 & 1 \\ 0 & -1 & 0 \end{bmatrix}$
of the mass-spring system coupled to a second spring. -/
noncomputable def massSpringJ3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![-1, 0, 1], ![0, -1, 0]]

/-- Extended energy matrix $Q_3(k, m, \kappa) = \mathrm{diag}(k, m^{-1}, \kappa)$ with second
spring stiffness $\kappa$. -/
noncomputable def massSpringQ3 (k m κVal : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![k, m⁻¹, κVal]

/-- Coordinate evaluation of `(massSpringJ2 * massSpringQ2 k m) *ᵥ z`. -/
private theorem massSpringJ2_mul_Q2_mulVec (k m : ℝ) (z : Fin 2 → ℝ) :
    (massSpringJ2 * massSpringQ2 k m) *ᵥ z = ![m⁻¹ * z 1, -(k * z 0)] := by
  ext i
  fin_cases i <;>
    simp [massSpringJ2, massSpringQ2, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- Coordinate evaluation of `(massSpringJ3 * massSpringQ3 k m κVal) *ᵥ z`. -/
private theorem massSpringJ3_mul_Q3_mulVec (k m κVal : ℝ) (z : Fin 3 → ℝ) :
    (massSpringJ3 * massSpringQ3 k m κVal) *ᵥ z =
      ![m⁻¹ * z 1, -(k * z 0) + κVal * z 2, -(m⁻¹ * z 1)] := by
  ext i
  fin_cases i <;>
    simp [massSpringJ3, massSpringQ3, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_three]

/-- Output pairing `![0, 1] ⬝ᵥ (massSpringQ2 k m *ᵥ z) = m⁻¹ * z 1`. -/
private theorem massSpring_output_dotProduct (k m : ℝ) (z : Fin 2 → ℝ) :
    ![(0 : ℝ), 1] ⬝ᵥ (massSpringQ2 k m *ᵥ z) = m⁻¹ * z 1 := by
  simp [massSpringQ2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Port-Hamiltonian emergence from the extended planar mass-spring system: along any trajectory
$z = (x, p, \upsilon)$ of $\dot{z} = J_3 Q_3(k, m, \kappa(t)) z$ with $m \neq 0$, setting
$x_p = (x, p)$, $u(t) = \kappa(t) \upsilon(t)$, and $y(t) = -\dot{\upsilon}(t)$ yields the
port-Hamiltonian state equation, output equation $y = [0, 1]^\top Q_2 x_p = p / m$, and power
balance $\frac{\mathrm{d}}{\mathrm{d}t} H(x_p(t)) = u(t) y(t)$. -/
theorem massSpring_portHamiltonian_of_extended (k m : ℝ) (hm : m ≠ 0) (κ : ℝ → ℝ)
    (z : ℝ → (Fin 3 → ℝ))
    (hz : ∀ t, HasDerivAt z ((massSpringJ3 * massSpringQ3 k m (κ t)) *ᵥ z t) t) :
    let x_p : ℝ → (Fin 2 → ℝ) := fun t ↦ ![z t 0, z t 1]
    let u : ℝ → ℝ := fun t ↦ κ t * z t 2
    let y : ℝ → ℝ := fun t ↦ -deriv (fun s ↦ z s 2) t
    (∀ t, HasDerivAt x_p ((massSpringJ2 * massSpringQ2 k m) *ᵥ x_p t + ![0, u t]) t) ∧
      (∀ t, y t = ![(0 : ℝ), 1] ⬝ᵥ (massSpringQ2 k m *ᵥ x_p t) ∧ y t = z t 1 / m) ∧
      (∀ t, HasDerivAt (fun s ↦ massSpringEnergy k m (x_p s)) (u t * y t) t) := by
  intro x_p u y
  have hcomp : ∀ (t : ℝ) (i : Fin 3),
      HasDerivAt (fun s ↦ z s i) (((massSpringJ3 * massSpringQ3 k m (κ t)) *ᵥ z t) i) t :=
    fun t i ↦ hasDerivAt_pi.mp (hz t) i
  have h0 : ∀ t, HasDerivAt (fun s ↦ z s 0) (m⁻¹ * z t 1) t := fun t ↦ by
    simpa [massSpringJ3_mul_Q3_mulVec] using hcomp t 0
  have h1 : ∀ t, HasDerivAt (fun s ↦ z s 1) (-(k * z t 0) + κ t * z t 2) t := fun t ↦ by
    simpa [massSpringJ3_mul_Q3_mulVec] using hcomp t 1
  have h2 : ∀ t, HasDerivAt (fun s ↦ z s 2) (-(m⁻¹ * z t 1)) t := fun t ↦ by
    simpa [massSpringJ3_mul_Q3_mulVec] using hcomp t 2
  refine ⟨fun t ↦ hasDerivAt_pi.mpr fun i ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · fin_cases i
    · simpa [x_p, u, massSpringJ2_mul_Q2_mulVec] using h0 t
    · simpa [x_p, u, massSpringJ2_mul_Q2_mulVec] using h1 t
  · have hy : y t = m⁻¹ * z t 1 := by dsimp [y]; rw [(h2 t).deriv, neg_neg]
    exact ⟨by rw [hy, massSpring_output_dotProduct]; rfl, by rw [hy, div_eq_mul_inv, mul_comm]⟩
  · have hfun : (fun s ↦ massSpringEnergy k m (x_p s)) =
        ((fun s ↦ (k / 2) * (z s 0) ^ 2) + fun s ↦ (z s 1) ^ 2 / (2 * m)) := by
      funext s; simp [massSpringEnergy, x_p]
    have hy : y t = m⁻¹ * z t 1 := by dsimp [y]; rw [(h2 t).deriv, neg_neg]
    rw [hfun]
    convert (((h0 t).pow 2).const_mul (k / 2)).add (((h1 t).pow 2).div_const (2 * m)) using 1
    rw [hy]; dsimp [u]; field_simp [hm]; ring

/-- Input-product invariance for extended mass-spring models: for $m \neq 0$, two extended
trajectories $(z_1, \kappa_1)$ and $(z_2, \kappa_2)$ with identical mass position $x$, momentum $p$,
and force product $\kappa_1 \upsilon_1 = \kappa_2 \upsilon_2$ induce identical port-Hamiltonian
triples $(x_p, u, y)$. -/
theorem massSpring_extended_same_port_dynamics (k m : ℝ) (hm : m ≠ 0)
    (κ₁ κ₂ : ℝ → ℝ) (z₁ z₂ : ℝ → (Fin 3 → ℝ))
    (hz₁ : ∀ t, HasDerivAt z₁ ((massSpringJ3 * massSpringQ3 k m (κ₁ t)) *ᵥ z₁ t) t)
    (hz₂ : ∀ t, HasDerivAt z₂ ((massSpringJ3 * massSpringQ3 k m (κ₂ t)) *ᵥ z₂ t) t)
    (hx_eq : ∀ t, z₁ t 0 = z₂ t 0) (hp_eq : ∀ t, z₁ t 1 = z₂ t 1)
    (hu_eq : ∀ t, κ₁ t * z₁ t 2 = κ₂ t * z₂ t 2) :
    (fun t ↦ ![z₁ t 0, z₁ t 1]) = (fun t ↦ ![z₂ t 0, z₂ t 1]) ∧
      (fun t ↦ κ₁ t * z₁ t 2) = (fun t ↦ κ₂ t * z₂ t 2) ∧
      (fun t ↦ -deriv (fun s ↦ z₁ s 2) t) = (fun t ↦ -deriv (fun s ↦ z₂ s 2) t) := by
  have hy₁ := (massSpring_portHamiltonian_of_extended k m hm κ₁ z₁ hz₁).2.1
  have hy₂ := (massSpring_portHamiltonian_of_extended k m hm κ₂ z₂ hz₂).2.1
  refine ⟨funext fun t ↦ ?_, funext hu_eq, funext fun t ↦ ?_⟩
  · rw [hx_eq t, hp_eq t]
  · have h1 := (hy₁ t).2; have h2 := (hy₂ t).2; dsimp at h1 h2; rw [h1, h2, hp_eq t]

end MassSpring

/-! ### Morphisms, category of continuous machines, and monomorphisms -/

/-- A morphism $\Phi : \mathcal{M} \to \mathcal{M}'$ of continuous machines consists of a
behaviour morphism $\beta : \mathfrak{B} \to \mathfrak{B}'$ together with port morphisms either
aligned (`direct`: $\eta : \mathfrak{E} \to \mathfrak{E}'$, $\alpha : \mathfrak{A} \to
\mathfrak{A}'$) or swapped (`swapped`: $\eta : \mathfrak{E} \to \mathfrak{A}'$,
$\alpha : \mathfrak{A} \to \mathfrak{E}'$), making both projection squares commute. -/
inductive ContMachineHom (M M' : ContMachine) : Type
  | direct (β : M.B ⟶ M'.B) (η : M.E ⟶ M'.E) (α : M.A ⟶ M'.A)
      (commE : β ≫ M'.φE = M.φE ≫ η) (commA : β ≫ M'.φA = M.φA ≫ α) : ContMachineHom M M'
  | swapped (β : M.B ⟶ M'.B) (η : M.E ⟶ M'.A) (α : M.A ⟶ M'.E)
      (commA : β ≫ M'.φA = M.φE ≫ η) (commE : β ≫ M'.φE = M.φA ≫ α) : ContMachineHom M M'

namespace ContMachineHom

/-- Underlying behaviour-sheaf morphism $\beta : \mathcal{M}.\mathfrak{B} \to
\mathcal{M}'.\mathfrak{B}$ of a morphism of continuous machines. -/
@[expose] def β {M M' : ContMachine} : ContMachineHom M M' → (M.B ⟶ M'.B)
  | .direct β _ _ _ _ => β
  | .swapped β _ _ _ _ => β

/-- Behaviour component of a `direct` morphism. -/
@[simp] theorem β_direct {M M' : ContMachine} (β : M.B ⟶ M'.B) (η : M.E ⟶ M'.E)
    (α : M.A ⟶ M'.A) (commE : β ≫ M'.φE = M.φE ≫ η) (commA : β ≫ M'.φA = M.φA ≫ α) :
    (direct β η α commE commA).β = β := rfl

/-- Behaviour component of a `swapped` morphism. -/
@[simp] theorem β_swapped {M M' : ContMachine} (β : M.B ⟶ M'.B) (η : M.E ⟶ M'.A)
    (α : M.A ⟶ M'.E) (commA : β ≫ M'.φA = M.φE ≫ η) (commE : β ≫ M'.φE = M.φA ≫ α) :
    (swapped β η α commA commE).β = β := rfl

/-- Composition of morphisms of continuous machines across all direct/swapped combinations. -/
def comp {M₁ M₂ M₃ : ContMachine} :
    ContMachineHom M₁ M₂ → ContMachineHom M₂ M₃ → ContMachineHom M₁ M₃
  | .direct β₁ η₁ α₁ hE₁ hA₁, .direct β₂ η₂ α₂ hE₂ hA₂ =>
      .direct (β₁ ≫ β₂) (η₁ ≫ η₂) (α₁ ≫ α₂)
        (by rw [Category.assoc, hE₂, ← Category.assoc, hE₁, Category.assoc])
        (by rw [Category.assoc, hA₂, ← Category.assoc, hA₁, Category.assoc])
  | .direct β₁ η₁ α₁ hE₁ hA₁, .swapped β₂ η₂ α₂ hA₂ hE₂ =>
      .swapped (β₁ ≫ β₂) (η₁ ≫ η₂) (α₁ ≫ α₂)
        (by rw [Category.assoc, hA₂, ← Category.assoc, hE₁, Category.assoc])
        (by rw [Category.assoc, hE₂, ← Category.assoc, hA₁, Category.assoc])
  | .swapped β₁ η₁ α₁ hA₁ hE₁, .direct β₂ η₂ α₂ hE₂ hA₂ =>
      .swapped (β₁ ≫ β₂) (η₁ ≫ α₂) (α₁ ≫ η₂)
        (by rw [Category.assoc, hA₂, ← Category.assoc, hA₁, Category.assoc])
        (by rw [Category.assoc, hE₂, ← Category.assoc, hE₁, Category.assoc])
  | .swapped β₁ η₁ α₁ hA₁ hE₁, .swapped β₂ η₂ α₂ hA₂ hE₂ =>
      .direct (β₁ ≫ β₂) (η₁ ≫ α₂) (α₁ ≫ η₂)
        (by rw [Category.assoc, hE₂, ← Category.assoc, hA₁, Category.assoc])
        (by rw [Category.assoc, hA₂, ← Category.assoc, hE₁, Category.assoc])

end ContMachineHom

/-- Category structure on `ContMachine` with morphisms given by `ContMachineHom`. -/
instance : CategoryTheory.Category ContMachine where
  Hom := ContMachineHom
  id M := ContMachineHom.direct (𝟙 M.B) (𝟙 M.E) (𝟙 M.A) (by simp) (by simp)
  comp f g := ContMachineHom.comp f g
  id_comp f := by cases f <;> simp [ContMachineHom.comp]
  comp_id f := by cases f <;> simp [ContMachineHom.comp]
  assoc f g h := by cases f <;> cases g <;> cases h <;> simp [ContMachineHom.comp]

namespace ContMachineHom

/-- Behaviour component of the identity morphism on a continuous machine. -/
@[simp] theorem id_β (M : ContMachine) : (𝟙 M : M ⟶ M).β = 𝟙 M.B := rfl

/-- Behaviour component of a composite morphism of continuous machines. -/
@[simp] theorem comp_β {M₁ M₂ M₃ : ContMachine} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) :
    (f ≫ g).β = f.β ≫ g.β := by
  cases f <;> cases g <;> rfl

end ContMachineHom

namespace ContMachine

/-- Swapping the two port sheaves $\mathfrak{E}$ and $\mathfrak{A}$ (and projections
$\varphi_{\mathfrak{E}}$ and $\varphi_{\mathfrak{A}}$) of a continuous machine. -/
@[expose] def swap (M : ContMachine) : ContMachine :=
  ofProjections M.B M.A M.E M.φE M.φA

/-- Behaviour sheaf of `M.swap` is `M.B`. -/
@[simp] theorem swap_B (M : ContMachine) : M.swap.B = M.B := rfl

/-- First port sheaf of `M.swap` is `M.A`. -/
@[simp] theorem swap_E (M : ContMachine) : M.swap.E = M.A := rfl

/-- Second port sheaf of `M.swap` is `M.E`. -/
@[simp] theorem swap_A (M : ContMachine) : M.swap.A = M.E := rfl

/-- First port projection of `M.swap` is `M.φE`. -/
@[simp] theorem swap_φA (M : ContMachine) : M.swap.φA = M.φE :=
  ofProjections_φA M.B M.A M.E M.φE M.φA

/-- Second port projection of `M.swap` is `M.φA`. -/
@[simp] theorem swap_φE (M : ContMachine) : M.swap.φE = M.φA :=
  ofProjections_φE M.B M.A M.E M.φE M.φA

/-- Canonical isomorphism between a continuous machine $M$ and its port-swapped machine
$M.\mathrm{swap}$. -/
def swapIso (M : ContMachine) : M ≅ M.swap where
  hom := ContMachineHom.swapped (𝟙 M.B) (𝟙 M.E) (𝟙 M.A) (by simp) (by simp)
  inv := ContMachineHom.swapped (𝟙 M.B) (𝟙 M.A) (𝟙 M.E) (by simp) (by simp)
  hom_inv_id := by change ContMachineHom.comp _ _ = 𝟙 M; simp [ContMachineHom.comp]; rfl
  inv_hom_id := by change ContMachineHom.comp _ _ = 𝟙 M.swap; simp [ContMachineHom.comp]; rfl

end ContMachine

/-- Initial empty continuous interval sheaf assigning `PEmpty` to every interval. -/
@[expose] def emptySheaf : ContIntervalSheaf where
  presheaf :=
    { obj := fun _ ↦ PEmpty
      map := fun _ ↦ TypeCat.ofHom PEmpty.elim
      map_id := by intro _; ext x; exact PEmpty.elim x
      map_comp := by intro _ _ _ _ _; ext x; exact PEmpty.elim x }
  isSheaf :=
    { locality := fun _ _ _ x _ _ _ ↦ PEmpty.elim x
      gluing := fun _ _ _ x₁ _ _ ↦ PEmpty.elim x₁ }

/-- Canonical morphism from `emptySheaf` to any continuous interval sheaf `F`. -/
def emptySheafHom (F : ContIntervalSheaf) : emptySheaf ⟶ F where
  natTrans :=
    { app := fun _ ↦ TypeCat.ofHom PEmpty.elim
      naturality := fun {_ _} _ ↦ by ext x; exact PEmpty.elim x }

/-- Every morphism out of `emptySheaf` equals `emptySheafHom`. -/
theorem emptySheafHom_unique {F : ContIntervalSheaf} (f : emptySheaf ⟶ F) :
    f = emptySheafHom F := by
  ext τ x; exact PEmpty.elim x

/-- Any two morphisms out of `emptySheaf` with the same target sheaf are equal. -/
private theorem emptySheafHom_eq {F : ContIntervalSheaf} (f g : emptySheaf ⟶ F) : f = g :=
  (emptySheafHom_unique f).trans (emptySheafHom_unique g).symm

/-- Congruence helper for `ContMachineHom.direct`. -/
private theorem ContMachineHom.direct_congr {M M' : ContMachine}
    {β₁ β₂ : M.B ⟶ M'.B} {η₁ η₂ : M.E ⟶ M'.E} {α₁ α₂ : M.A ⟶ M'.A}
    (hβ : β₁ = β₂) (hη : η₁ = η₂) (hα : α₁ = α₂)
    (hE₁ : β₁ ≫ M'.φE = M.φE ≫ η₁) (hA₁ : β₁ ≫ M'.φA = M.φA ≫ α₁)
    (hE₂ : β₂ ≫ M'.φE = M.φE ≫ η₂) (hA₂ : β₂ ≫ M'.φA = M.φA ≫ α₂) :
    ContMachineHom.direct β₁ η₁ α₁ hE₁ hA₁ = ContMachineHom.direct β₂ η₂ α₂ hE₂ hA₂ := by
  subst hβ; subst hη; subst hα; rfl

namespace ContMachine

/-- Direct-morphism monomorphism characterization: a direct morphism `.direct β η α _ _` is a
categorical monomorphism in `ContMachine` if and only if each of `β`, `η`, and `α` is a
monomorphism in `ContIntervalSheaf`. -/
theorem mono_direct_iff {M M' : ContMachine} (β : M.B ⟶ M'.B) (η : M.E ⟶ M'.E)
    (α : M.A ⟶ M'.A) (hE : β ≫ M'.φE = M.φE ≫ η) (hA : β ≫ M'.φA = M.φA ≫ α) :
    Mono (X := M) (Y := M') (ContMachineHom.direct β η α hE hA) ↔ Mono β ∧ Mono η ∧ Mono α := by
  let Φ : M ⟶ M' := ContMachineHom.direct β η α hE hA
  constructor
  · intro hΦ
    have hη : Mono η := ⟨fun {X} u₁ u₂ hu ↦ by
      let N : ContMachine := ⟨emptySheaf, X, emptySheaf, emptySheafHom _⟩
      let g₁ : N ⟶ M := ContMachineHom.direct (emptySheafHom M.B) u₁ (emptySheafHom M.A)
        (emptySheafHom_eq _ _) (emptySheafHom_eq _ _)
      let g₂ : N ⟶ M := ContMachineHom.direct (emptySheafHom M.B) u₂ (emptySheafHom M.A)
        (emptySheafHom_eq _ _) (emptySheafHom_eq _ _)
      have hcomp : g₁ ≫ Φ = g₂ ≫ Φ := by
        change ContMachineHom.comp g₁ Φ = ContMachineHom.comp g₂ Φ
        dsimp [g₁, g₂, Φ, ContMachineHom.comp]
        exact ContMachineHom.direct_congr (emptySheafHom_eq _ _) hu (emptySheafHom_eq _ _)
          _ _ _ _
      exact (ContMachineHom.direct.inj ((cancel_mono Φ).mp hcomp)).2.1⟩
    have hα : Mono α := ⟨fun {X} u₁ u₂ hu ↦ by
      let N : ContMachine := ⟨emptySheaf, emptySheaf, X, emptySheafHom _⟩
      let g₁ : N ⟶ M := ContMachineHom.direct (emptySheafHom M.B) (emptySheafHom M.E) u₁
        (emptySheafHom_eq _ _) (emptySheafHom_eq _ _)
      let g₂ : N ⟶ M := ContMachineHom.direct (emptySheafHom M.B) (emptySheafHom M.E) u₂
        (emptySheafHom_eq _ _) (emptySheafHom_eq _ _)
      have hcomp : g₁ ≫ Φ = g₂ ≫ Φ := by
        change ContMachineHom.comp g₁ Φ = ContMachineHom.comp g₂ Φ
        dsimp [g₁, g₂, Φ, ContMachineHom.comp]
        exact ContMachineHom.direct_congr (emptySheafHom_eq _ _) (emptySheafHom_eq _ _) hu
          _ _ _ _
      exact (ContMachineHom.direct.inj ((cancel_mono Φ).mp hcomp)).2.2⟩
    have hβ : Mono β := ⟨fun {X} v₁ v₂ hv ↦ by
      have hvE : v₁ ≫ M.φE = v₂ ≫ M.φE := (cancel_mono η).mp <| by
        rw [Category.assoc, ← hE, ← Category.assoc, hv, Category.assoc, hE, ← Category.assoc]
      have hvA : v₁ ≫ M.φA = v₂ ≫ M.φA := (cancel_mono α).mp <| by
        rw [Category.assoc, ← hA, ← Category.assoc, hv, Category.assoc, hA, ← Category.assoc]
      let N : ContMachine := ⟨X, M.E, M.A, v₁ ≫ M.φ⟩
      have hN_φE : N.φE = v₁ ≫ M.φE := by simp [ContMachine.φE, N, Category.assoc]
      have hN_φA : N.φA = v₁ ≫ M.φA := by simp [ContMachine.φA, N, Category.assoc]
      let g₁ : N ⟶ M := ContMachineHom.direct v₁ (𝟙 M.E) (𝟙 M.A)
        (by rw [Category.comp_id, hN_φE]) (by rw [Category.comp_id, hN_φA])
      let g₂ : N ⟶ M := ContMachineHom.direct v₂ (𝟙 M.E) (𝟙 M.A)
        (by rw [Category.comp_id, hN_φE, hvE]) (by rw [Category.comp_id, hN_φA, hvA])
      have hcomp : g₁ ≫ Φ = g₂ ≫ Φ := by
        change ContMachineHom.comp g₁ Φ = ContMachineHom.comp g₂ Φ
        dsimp [g₁, g₂, Φ, ContMachineHom.comp]
        exact ContMachineHom.direct_congr hv rfl rfl _ _ _ _
      exact (ContMachineHom.direct.inj ((cancel_mono Φ).mp hcomp)).1⟩
    exact ⟨hβ, hη, hα⟩
  · rintro ⟨hβ, hη, hα⟩
    refine ⟨fun {N} g₁ g₂ hcomp ↦ ?_⟩
    change ContMachineHom.comp g₁ Φ = ContMachineHom.comp g₂ Φ at hcomp
    cases g₁ with
    | direct β₁ η₁ α₁ hE₁ hA₁ =>
      cases g₂ with
      | direct β₂ η₂ α₂ hE₂ hA₂ =>
        dsimp [Φ, ContMachineHom.comp] at hcomp
        obtain ⟨hβ', hη', hα'⟩ := ContMachineHom.direct.inj hcomp
        have eβ := (cancel_mono β).mp hβ'; have eη := (cancel_mono η).mp hη'
        have eα := (cancel_mono α).mp hα'; subst eβ; subst eη; subst eα; rfl
      | swapped β₂ η₂ α₂ hA₂ hE₂ => dsimp [Φ, ContMachineHom.comp] at hcomp; cases hcomp
    | swapped β₁ η₁ α₁ hA₁ hE₁ =>
      cases g₂ with
      | direct β₂ η₂ α₂ hE₂ hA₂ => dsimp [Φ, ContMachineHom.comp] at hcomp; cases hcomp
      | swapped β₂ η₂ α₂ hA₂ hE₂ =>
        dsimp [Φ, ContMachineHom.comp] at hcomp
        obtain ⟨hβ', hη', hα'⟩ := ContMachineHom.swapped.inj hcomp
        have eβ := (cancel_mono β).mp hβ'; have eη := (cancel_mono α).mp hη'
        have eα := (cancel_mono η).mp hα'; subst eβ; subst eη; subst eα; rfl

/-- Swapped-morphism monomorphism characterization: a swapped morphism `.swapped β η α _ _` is
a categorical monomorphism in `ContMachine` if and only if each of `β`, `η`, and `α` is a
monomorphism in `ContIntervalSheaf`. -/
theorem mono_swapped_iff {M M' : ContMachine} (β : M.B ⟶ M'.B) (η : M.E ⟶ M'.A)
    (α : M.A ⟶ M'.E) (hA : β ≫ M'.φA = M.φE ≫ η) (hE : β ≫ M'.φE = M.φA ≫ α) :
    Mono (X := M) (Y := M') (ContMachineHom.swapped β η α hA hE) ↔ Mono β ∧ Mono η ∧ Mono α := by
  let Φ : M ⟶ M' := ContMachineHom.swapped β η α hA hE
  let Ψ : M ⟶ M'.swap := Φ ≫ M'.swapIso.hom
  let β' : M.B ⟶ M'.swap.B := β
  let η' : M.E ⟶ M'.swap.E := η
  let α' : M.A ⟶ M'.swap.A := α
  have hΨ_eq : Ψ = ContMachineHom.direct β' η' α'
      (by simpa [swap_φE] using hA) (by simpa [swap_φA] using hE) := by
    change ContMachineHom.comp Φ M'.swapIso.hom = _
    dsimp [Φ, swapIso, ContMachineHom.comp]
    exact ContMachineHom.direct_congr (Category.comp_id β') (Category.comp_id η')
      (Category.comp_id α') _ _ _ _
  have hmono_equiv : Mono Φ ↔ Mono Ψ := by
    constructor
    · intro _; exact mono_comp Φ M'.swapIso.hom
    · intro hΨ
      have hΦ : Φ = Ψ ≫ M'.swapIso.inv := by
        dsimp [Ψ]; rw [Category.assoc, M'.swapIso.hom_inv_id, Category.comp_id]
      rw [hΦ]
      exact mono_comp Ψ M'.swapIso.inv
  rw [hmono_equiv, hΨ_eq, mono_direct_iff]
  rfl

/-- Exact characterization of categorical monomorphisms in `ContMachine`: a machine morphism is
monic if and only if all three component sheaf morphisms are monic in `ContIntervalSheaf`. -/
theorem mono_iff {M M' : ContMachine} (Φ : M ⟶ M') :
    Mono Φ ↔ match Φ with
      | .direct β η α _ _ => Mono β ∧ Mono η ∧ Mono α
      | .swapped β η α _ _ => Mono β ∧ Mono η ∧ Mono α := by
  cases Φ with
  | direct β η α hE hA => exact mono_direct_iff β η α hE hA
  | swapped β η α hA hE => exact mono_swapped_iff β η α hA hE

/-- Any monomorphism of continuous machines induces a monomorphism on behaviour sheaves. -/
theorem mono_β_of_mono {M M' : ContMachine} {Φ : M ⟶ M'} (hΦ : Mono Φ) : Mono Φ.β := by
  cases Φ with
  | direct β η α hE hA => exact ((mono_direct_iff β η α hE hA).mp hΦ).1
  | swapped β η α hA hE => exact ((mono_swapped_iff β η α hA hE).mp hΦ).1

/-- A continuous machine $\mathcal{M}$ is a subsystem of $\mathcal{M}'$ if there exists a
categorical monomorphism $\Phi : \mathcal{M} \hookrightarrow \mathcal{M}'$. -/
@[expose] def IsSubsystem (M M' : ContMachine) : Prop := ∃ Φ : M ⟶ M', Mono Φ

/-- Definitional unfolding of `ContMachine.IsSubsystem`. -/
theorem IsSubsystem_def (M M' : ContMachine) :
    M.IsSubsystem M' ↔ ∃ Φ : M ⟶ M', Mono Φ := Iff.rfl

/-- Every continuous machine is a subsystem of itself. -/
theorem IsSubsystem.refl (M : ContMachine) : M.IsSubsystem M := ⟨𝟙 M, inferInstance⟩

/-- The subsystem relation on continuous machines is transitive. -/
theorem IsSubsystem.trans {M₁ M₂ M₃ : ContMachine}
    (h₁ : M₁.IsSubsystem M₂) (h₂ : M₂.IsSubsystem M₃) : M₁.IsSubsystem M₃ := by
  obtain ⟨Φ₁, hΦ₁⟩ := h₁; obtain ⟨Φ₂, hΦ₂⟩ := h₂; exact ⟨Φ₁ ≫ Φ₂, mono_comp Φ₁ Φ₂⟩

end ContMachine

/-! ### Constant continuous interval sheaves and port-controlled systems -/

/-- Constant continuous interval sheaf $\underline{X}$ assigning the set $X$ to every interval
and the identity map to every interval inclusion. -/
@[expose] def constSheaf (X : Type) : ContIntervalSheaf where
  presheaf :=
    { obj := fun _ ↦ X
      map := fun _ ↦ 𝟙 X
      map_id := by intro _; rfl
      map_comp := by intro _ _ _ _ _; rfl }
  isSheaf :=
    { locality := fun _ _ _ _ _ hleft _ ↦ hleft
      gluing := fun _ _ _ x₁ _ hcompat ↦ ⟨x₁, rfl, hcompat.symm⟩ }

/-- Restriction maps on `constSheaf X` act as the identity. -/
@[simp] theorem constSheaf_map_apply (X : Type) {A B : ContIntervalᵒᵖ} (f : A ⟶ B) (x : X) :
    (constSheaf X).presheaf.map f x = x := rfl

/-- Sheaf morphism between constant continuous interval sheaves induced by $f : X \to Y$. -/
@[expose] def constSheafHom {X Y : Type} (f : X → Y) : constSheaf X ⟶ constSheaf Y where
  natTrans := { app := fun _ ↦ TypeCat.ofHom f, naturality := fun {_ _} _ ↦ rfl }

/-- Evaluation of `constSheafHom f` on a section. -/
@[simp] theorem constSheafHom_app_apply {X Y : Type} (f : X → Y) (A : ContIntervalᵒᵖ) (x : X) :
    (constSheafHom f).app A x = f x := rfl

/-- Unique sheaf morphism from any continuous interval sheaf `F` into `constSheaf PUnit`. -/
def constPUnitHom (F : ContIntervalSheaf) : F ⟶ constSheaf PUnit where
  natTrans :=
    { app := fun _ ↦ TypeCat.ofHom (fun _ ↦ PUnit.unit)
      naturality := fun {_ _} _ ↦ by ext _; rfl }

/-- Every sheaf morphism into `constSheaf PUnit` equals `constPUnitHom`. -/
theorem hom_constPUnit_eq {F : ContIntervalSheaf} (f : F ⟶ constSheaf PUnit) :
    f = constPUnitHom F := by ext _ _; rfl

/-- Two constant continuous interval sheaves $\underline{X}$ and $\underline{Y}$ are isomorphic
in `ContIntervalSheaf` if and only if $X$ and $Y$ are in bijection. -/
theorem nonempty_constSheaf_iso_iff (X Y : Type) :
    Nonempty (constSheaf X ≅ constSheaf Y) ↔ Nonempty (X ≃ Y) := by
  constructor
  · rintro ⟨e⟩
    let z : ContIntervalᵒᵖ := op zeroInterval
    refine ⟨⟨fun x ↦ e.hom.app z x, fun y ↦ e.inv.app z y, ?_, ?_⟩⟩
    · intro x
      exact congr_fun (congr_arg TypeCat.homEquiv
        (congr_arg (fun η : constSheaf X ⟶ constSheaf X ↦ η.app z) e.hom_inv_id)) x
    · intro y
      exact congr_fun (congr_arg TypeCat.homEquiv
        (congr_arg (fun η : constSheaf Y ⟶ constSheaf Y ↦ η.app z) e.inv_hom_id)) y
  · rintro ⟨e⟩
    refine ⟨⟨constSheafHom e.toFun, constSheafHom e.symm, ?_, ?_⟩⟩
    · ext _ x; exact e.left_inv x
    · ext _ y; exact e.right_inv y

/-- Any two constant continuous interval sheaves built from singleton (`Unique`) types are
isomorphic. -/
theorem nonempty_constSheaf_iso_of_unique (X Y : Type) [Unique X] [Unique Y] :
    Nonempty (constSheaf X ≅ constSheaf Y) :=
  (nonempty_constSheaf_iso_iff X Y).mpr ⟨Equiv.ofUnique X Y⟩

/-- Counterexample refuting the unqualified claim that all constant continuous interval sheaves
are isomorphic: `constSheaf (Fin 1)` and `constSheaf (Fin 2)` are not isomorphic. -/
theorem not_nonempty_constSheaf_iso_fin1_fin2 :
    ¬ Nonempty (constSheaf (Fin 1) ≅ constSheaf (Fin 2)) := by
  rw [nonempty_constSheaf_iso_iff]
  rintro ⟨e⟩
  have h := congr_arg e (Subsingleton.elim (e.symm 0) (e.symm 1))
  simp at h

/-- A continuous machine $\mathcal{M}'$ is a port-controlled $\mathfrak{B}_0$-system with
interface $(\mathcal{M}_{\mathrm{int}}, A_{\mathrm{emb}})$ if there exist a singleton constant
output sheaf $\underline{O}$, a closed machine $\mathcal{M}_0 = (\mathfrak{B}_0, \underline{O},
\mathfrak{A}_0, \varphi_0)$, and monomorphisms $\Phi_0 : \mathcal{M}_0 \hookrightarrow
\mathcal{M}_{\mathrm{int}}$, $\Psi : \mathcal{M}_0 \hookrightarrow \mathcal{M}'$, and
$\Xi : \mathcal{M}' \hookrightarrow \mathcal{M}_{\mathrm{int}}$ such that $\Phi_0.\beta =
A_{\mathrm{emb}}$ and $\Psi \gg \Xi = \Phi_0$. -/
def IsPortControlledSystem (B₀ : ContIntervalSheaf) {M_int : ContMachine}
    (A_emb : B₀ ⟶ M_int.B) (M' : ContMachine) : Prop :=
  ∃ (O_set : Type) (_ : Unique O_set) (A₀ : ContIntervalSheaf)
    (φ₀ : B₀ ⟶ A₀.prod (constSheaf O_set)),
    let M₀ : ContMachine := ⟨B₀, constSheaf O_set, A₀, φ₀⟩
    ∃ (Φ₀ : M₀ ⟶ M_int) (Ψ : M₀ ⟶ M') (Ξ : M' ⟶ M_int),
      Φ₀.β = A_emb ∧ CategoryTheory.Mono Φ₀ ∧ CategoryTheory.Mono Ψ ∧
      CategoryTheory.Mono Ξ ∧ Ψ ≫ Ξ = Φ₀

/-- Definitional unfolding of `IsPortControlledSystem`. -/
theorem IsPortControlledSystem_def (B₀ : ContIntervalSheaf) {M_int : ContMachine}
    (A_emb : B₀ ⟶ M_int.B) (M' : ContMachine) :
    IsPortControlledSystem B₀ A_emb M' ↔
      ∃ (O_set : Type) (_ : Unique O_set) (A₀ : ContIntervalSheaf)
        (φ₀ : B₀ ⟶ A₀.prod (constSheaf O_set)),
        let M₀ : ContMachine := ⟨B₀, constSheaf O_set, A₀, φ₀⟩
        ∃ (Φ₀ : M₀ ⟶ M_int) (Ψ : M₀ ⟶ M') (Ξ : M' ⟶ M_int),
          Φ₀.β = A_emb ∧ CategoryTheory.Mono Φ₀ ∧ CategoryTheory.Mono Ψ ∧
          CategoryTheory.Mono Ξ ∧ Ψ ≫ Ξ = Φ₀ := Iff.rfl

/-- In any port-controlled system, the closed-behaviour embedding $A_{\mathrm{emb}}$ is a
monomorphism of continuous interval sheaves. -/
theorem IsPortControlledSystem.mono_emb {B₀ : ContIntervalSheaf}
    {M_int : ContMachine} {A_emb : B₀ ⟶ M_int.B}
    {M' : ContMachine} (h : IsPortControlledSystem B₀ A_emb M') :
    CategoryTheory.Mono A_emb := by
  obtain ⟨_, _, _, _, Φ₀, _, _, hβ, hΦ₀, _, _, _⟩ := h
  exact hβ ▸ ContMachine.mono_β_of_mono hΦ₀

/-- Every port-controlled system with interface $\mathcal{M}_{\mathrm{int}}$ is a subsystem of
$\mathcal{M}_{\mathrm{int}}$. -/
theorem IsPortControlledSystem.isSubsystem_interface {B₀ : ContIntervalSheaf}
    {M_int : ContMachine} {A_emb : B₀ ⟶ M_int.B}
    {M' : ContMachine} (h : IsPortControlledSystem B₀ A_emb M') : M'.IsSubsystem M_int := by
  obtain ⟨_, _, _, _, _, _, Ξ, _, _, _, hΞ, _⟩ := h; exact ⟨Ξ, hΞ⟩

/-- Every port-controlled $\mathfrak{B}_0$-system contains a closed machine with behaviour
$\mathfrak{B}_0$ and singleton constant output sheaf as a subsystem. -/
theorem IsPortControlledSystem.isSubsystem_closed {B₀ : ContIntervalSheaf}
    {M_int : ContMachine} {A_emb : B₀ ⟶ M_int.B}
    {M' : ContMachine} (h : IsPortControlledSystem B₀ A_emb M') :
    ∃ (O_set : Type) (_ : Unique O_set) (A₀ : ContIntervalSheaf)
      (φ₀ : B₀ ⟶ A₀.prod (constSheaf O_set)),
      (⟨B₀, constSheaf O_set, A₀, φ₀⟩ : ContMachine).IsSubsystem M' := by
  obtain ⟨O_set, hO, A₀, φ₀, _, Ψ, _, _, _, hΨ, _⟩ := h; exact ⟨O_set, hO, A₀, φ₀, Ψ, hΨ⟩

/-- Convenient introduction lemma for `IsPortControlledSystem` using `O_set = PUnit`, taking
the closed-system input sheaf `A₀`, projection `φA₀ : B₀ ⟶ A₀`, and monic embeddings `Ψ` and
`Ξ` whose behaviour components compose to `A_emb`. -/
theorem IsPortControlledSystem.mk_of_punit {B₀ : ContIntervalSheaf} {M_int : ContMachine}
    {A_emb : B₀ ⟶ M_int.B} {M' : ContMachine}
    (A₀ : ContIntervalSheaf) (φA₀ : B₀ ⟶ A₀)
    (Ψ : ContMachine.ofProjections B₀ (constSheaf PUnit) A₀ φA₀ (constPUnitHom B₀) ⟶ M')
    (Ξ : M' ⟶ M_int) (hβ : Ψ.β ≫ Ξ.β = A_emb)
    (hΨ : CategoryTheory.Mono Ψ) (hΞ : CategoryTheory.Mono Ξ) :
    IsPortControlledSystem B₀ A_emb M' := by
  have hcomp_β : (Ψ ≫ Ξ).β = A_emb := by rw [ContMachineHom.comp_β]; exact hβ
  exact ⟨PUnit, inferInstance, A₀, ContIntervalSheaf.prodLift φA₀ (constPUnitHom B₀),
    Ψ ≫ Ξ, Ψ, Ξ, hcomp_β, mono_comp Ψ Ξ, hΨ, hΞ, rfl⟩

end Papers.arxiv_2406_01303
