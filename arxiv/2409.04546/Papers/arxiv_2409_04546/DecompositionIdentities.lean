module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Inductive description
   of quadratic Hom-Lie algebras with twist maps in the centroid", arXiv:2409.04546,
   https://arxiv.org/abs/2409.04546. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04546.Decomposition

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Section 2 Twist Maps, Induced Quadratic Algebra, Claims, and Cyclic Identities

Formalizes the twist-map decomposition (`phiMap`, `varphiMap`, `thetaMap`, `lMap`), dualized
twist identities (`varphiXi_symm`, `lXi_apply`), the induced quadratic Hom-Lie algebra on `Hsub`
(`Lemma \ref{h is cuadratica}`), equivariance equations `\eqref{T3}`–`\eqref{P}`,
`Claims \ref{tau y T_h}` and `\ref{tau y phi}`, and `Lemmas \ref{ciclica 1}`, `\ref{ciclica 2}`,
and `\ref{Im T}` from `main.tex` (`arXiv:2409.04546`,
lines 505–708).

## Main declarations

- `Papers.arxiv_2409_04546.Decomp.phiMap`, `varphiMap`, `thetaMap`, `lMap`, `varphiXi_symm`,
  `lXi_apply`: twist components and self-adjointness dualities `\eqref{sf2}` and `\eqref{sf0}`.
- `Papers.arxiv_2409_04546.Decomp.hQuadraticAlgebra`: `Lemma \ref{h is cuadratica}`.
- `Papers.arxiv_2409_04546.Decomp.claim_tau_theta`, `claim_tau_phi`:
  Claims `\ref{tau y T_h}` and `\ref{tau y phi}`.
- `Papers.arxiv_2409_04546.Decomp.ciclica1_iff`, `ciclica2_iff`, `rhoRangeThetaLieHom`:
  `Lemmas \ref{ciclica 1}`, `\ref{ciclica 2}`, and `\ref{Im T}`.

## Source correspondence

- `main.tex:505-708` (§2, Lemma `\ref{h is cuadratica}`, Claims `\ref{tau y T_h}` and
  `\ref{tau y phi}`, Lemmas `\ref{ciclica 1}`, `\ref{ciclica 2}`, `\ref{Im T}`).

## Formalization Notes

None in this module (equations `(A)`–`(E)` hold for any complement `S` satisfying `T ∘ Λ = 0`
and isotropy).
-/

public section

namespace Papers.arxiv_2409_04546

open scoped LinearMap

namespace Decomp
section
variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
variable {Q : HomLie.QuadraticAlgebra K L} {I : Ideal Q.toAlgebra} {Hsub S : Submodule K L}
variable (hH_disj : Disjoint Hsub (Ideal.orthogonal Q I).toSubmodule)
variable (hH_sup : Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule)

section TwistMaps
private noncomputable def twistToI (Q : HomLie.QuadraticAlgebra K L) (I : Ideal Q.toAlgebra)
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule) : L →ₗ[K] ↥I.toSubmodule where
  toFun x := ⟨Q.twist x, hrange ⟨x, rfl⟩⟩
  map_add' x y := Subtype.ext (map_add Q.twist x y)
  map_smul' c x := Subtype.ext (map_smul Q.twist c x)
variable (hrange : LinearMap.range Q.twist ≤ I.toSubmodule)
private noncomputable def projTwist (A : Submodule K L) {M : Submodule K L}
    (p : ↥I.toSubmodule →ₗ[K] ↥M) : ↥A →ₗ[K] ↥M :=
  p.comp ((twistToI Q I hrange).comp A.subtype)

/-- Twist projection `φ : ↥S →ₗ[K] ↥Hsub`. -/
noncomputable def phiMap : ↥S →ₗ[K] ↥Hsub := projTwist hrange S (projH hH_disj hH_sup)
@[simp] theorem phiMap_apply (x : ↥S) : phiMap hH_disj hH_sup hrange x =
    projH hH_disj hH_sup ⟨Q.twist x.1, hrange ⟨x.1, rfl⟩⟩ := by rfl
/-- Twist projection `varphi : ↥S →ₗ[K] ↥I⊥`. -/
noncomputable def varphiMap : ↥S →ₗ[K] ↥(Ideal.orthogonal Q I).toSubmodule :=
  projTwist hrange S (projOrth hH_disj hH_sup)
@[simp] theorem varphiMap_apply (x : ↥S) : varphiMap hH_disj hH_sup hrange x =
    projOrth hH_disj hH_sup ⟨Q.twist x.1, hrange ⟨x.1, rfl⟩⟩ := by rfl
/-- Twist projection `Θ : ↥Hsub →ₗ[K] ↥Hsub`. -/
noncomputable def thetaMap : ↥Hsub →ₗ[K] ↥Hsub := projTwist hrange Hsub (projH hH_disj hH_sup)
@[simp] theorem thetaMap_apply (u : ↥Hsub) : thetaMap hH_disj hH_sup hrange u =
    projH hH_disj hH_sup ⟨Q.twist u.1, hrange ⟨u.1, rfl⟩⟩ := by rfl
/-- Twist projection `L : ↥Hsub →ₗ[K] ↥I⊥`. -/
noncomputable def lMap : ↥Hsub →ₗ[K] ↥(Ideal.orthogonal Q I).toSubmodule :=
  projTwist hrange Hsub (projOrth hH_disj hH_sup)
@[simp] theorem lMap_apply (u : ↥Hsub) : lMap hH_disj hH_sup hrange u =
    projOrth hH_disj hH_sup ⟨Q.twist u.1, hrange ⟨u.1, rfl⟩⟩ := by rfl

/-- Twist decomposition `\eqref{descomposicion de T}` on `S`. -/
theorem twist_s_eq (x : ↥S) : Q.twist x.1 =
    (phiMap hH_disj hH_sup hrange x : L) + (varphiMap hH_disj hH_sup hrange x : L) :=
  (projH_add_projOrth hH_disj hH_sup ⟨Q.twist x.1, hrange ⟨x.1, rfl⟩⟩).symm
/-- Twist decomposition `\eqref{descomposicion de T}` on `Hsub`. -/
theorem twist_h_eq (u : ↥Hsub) : Q.twist u.1 =
    (thetaMap hH_disj hH_sup hrange u : L) + (lMap hH_disj hH_sup hrange u : L) :=
  (projH_add_projOrth hH_disj hH_sup ⟨Q.twist u.1, hrange ⟨u.1, rfl⟩⟩).symm
theorem twist_orth_eq_zero (hrange : LinearMap.range Q.twist ≤ I.toSubmodule)
    (α : ↥(Ideal.orthogonal Q I).toSubmodule) : Q.twist α.1 = 0 :=
  LinearMap.mem_ker.mp ((orth_le_ker_twist hrange) α.2)

section DualTwist
variable (hS_le : S ≤ Q.metric.orthogonal Hsub)
variable (hS_disj : Disjoint S (Ideal.orthogonal Q I).toSubmodule)
variable (hS_sup : S ⊔ (Ideal.orthogonal Q I).toSubmodule = Q.metric.orthogonal Hsub)

/-- Dualized map `varphi_ξ = ξ ∘ varphi : ↥S →ₗ[K] Dual K ↥S`. -/
noncomputable def varphiXi [FiniteDimensional K L] : ↥S →ₗ[K] Module.Dual K ↥S :=
  (xiEquiv hH_disj hH_sup hS_le hS_disj hS_sup).toLinearMap.comp (varphiMap hH_disj hH_sup hrange)
@[simp] theorem varphiXi_apply [FiniteDimensional K L] (x : ↥S) :
    varphiXi hH_disj hH_sup hrange hS_le hS_disj hS_sup x =
      xiEquiv hH_disj hH_sup hS_le hS_disj hS_sup (varphiMap hH_disj hH_sup hrange x) := by rfl
/-- Symmetry `\eqref{sf2}` (**A**): `varphi_ξ(x)(y) = varphi_ξ(y)(x)`. -/
theorem varphiXi_symm [FiniteDimensional K L] (x y : ↥S) :
    varphiXi hH_disj hH_sup hrange hS_le hS_disj hS_sup x y =
      varphiXi hH_disj hH_sup hrange hS_le hS_disj hS_sup y x := by
  have heval (a b : ↥S) :
      varphiXi hH_disj hH_sup hrange hS_le hS_disj hS_sup a b = Q.metric (Q.twist a.1) b.1 := by
    rw [varphiXi_apply, xiEquiv_apply, twist_s_eq hH_disj hH_sup hrange, map_add,
      LinearMap.add_apply, metric_h_s hS_le, zero_add]
  rw [heval x y, heval y x, Q.twist_isSelfAdjoint, Q.metric_symm]

/-- Dualized map `L_ξ = ξ ∘ L : ↥Hsub →ₗ[K] Dual K ↥S`. -/
noncomputable def lXi [FiniteDimensional K L] : ↥Hsub →ₗ[K] Module.Dual K ↥S :=
  (xiEquiv hH_disj hH_sup hS_le hS_disj hS_sup).toLinearMap.comp (lMap hH_disj hH_sup hrange)
@[simp] theorem lXi_apply_eq [FiniteDimensional K L] (u : ↥Hsub) :
    lXi hH_disj hH_sup hrange hS_le hS_disj hS_sup u =
      xiEquiv hH_disj hH_sup hS_le hS_disj hS_sup (lMap hH_disj hH_sup hrange u) := by rfl
/-- Duality `\eqref{sf0}`: `L_ξ(u)(x) = B_h(u, φ(x))`. -/
theorem lXi_apply [FiniteDimensional K L] (u : ↥Hsub) (x : ↥S) :
    lXi hH_disj hH_sup hrange hS_le hS_disj hS_sup u x =
      hMetric Q Hsub u (phiMap hH_disj hH_sup hrange x) := by
  rw [lXi_apply_eq, xiEquiv_apply, hMetric_apply]
  have h1 : Q.metric (lMap hH_disj hH_sup hrange u : L) x.1 =
      Q.metric (Q.twist u.1) x.1 := by
    rw [twist_h_eq hH_disj hH_sup hrange, map_add, LinearMap.add_apply, metric_h_s hS_le,
      zero_add]
  have h2 : Q.metric u.1 (phiMap hH_disj hH_sup hrange x : L) = Q.metric u.1 (Q.twist x.1) := by
    rw [twist_s_eq hH_disj hH_sup hrange, map_add, metric_h_orth hH_sup, add_zero]
  rw [h1, h2, Q.twist_isSelfAdjoint]

end DualTwist
end TwistMaps

section HQuadratic
variable (hrange : LinearMap.range Q.twist ≤ I.toSubmodule)

private lemma twist_hh_pair [HomLie.IsCentroidTwist Q.toAlgebra] (u v : ↥Hsub) :
    thetaMap hH_disj hH_sup hrange (hBracket hH_disj hH_sup u v) =
        hBracket hH_disj hH_sup (thetaMap hH_disj hH_sup hrange u) v ∧
      lMap hH_disj hH_sup hrange (hBracket hH_disj hH_sup u v) =
        gammaMap hH_disj hH_sup (thetaMap hH_disj hH_sup hrange u) v := by
  apply eq_of_hsub_add_orth hH_disj
  have h0 : Q.bracket (lMap hH_disj hH_sup hrange u : L) v.1 = 0 := by
    rw [Q.bracket_swap, bracket_ideal_orth_eq_zero ((le_sup_left.trans hH_sup.le) v.2)
      (lMap hH_disj hH_sup hrange u).2, neg_zero]
  let θ := thetaMap hH_disj hH_sup hrange; let L' := lMap hH_disj hH_sup hrange
  let hBr := hBracket hH_disj hH_sup; let γ := gammaMap hH_disj hH_sup
  rw [← show Q.twist (Q.bracket u.1 v.1) = (θ (hBr u v) : L) + (L' (hBr u v) : L) from by
      rw [bracket_hh_eq hH_disj hH_sup, map_add, twist_orth_eq_zero hrange, add_zero,
        twist_h_eq hH_disj hH_sup hrange],
    ← show Q.bracket (Q.twist u.1) v.1 = (hBr (θ u) v : L) + (γ (θ u) v : L) from by
      rw [twist_h_eq hH_disj hH_sup hrange u, map_add, LinearMap.add_apply, h0, add_zero,
        bracket_hh_eq hH_disj hH_sup],
    Q.twist_bracket_left u.1 v.1]

/-- Identity `\eqref{T1}`: `Θ([u, v]_h) = [Θ(u), v]_h`. -/
theorem theta_bracket_h [HomLie.IsCentroidTwist Q.toAlgebra] (u v : ↥Hsub) :
    thetaMap hH_disj hH_sup hrange (hBracket hH_disj hH_sup u v) =
      hBracket hH_disj hH_sup (thetaMap hH_disj hH_sup hrange u) v :=
  (twist_hh_pair hH_disj hH_sup hrange u v).1
/-- Identity `\eqref{T2}`: `L([u, v]_h) = γ(Θ(u), v)`. -/
theorem lMap_bracket_h [HomLie.IsCentroidTwist Q.toAlgebra] (u v : ↥Hsub) :
    lMap hH_disj hH_sup hrange (hBracket hH_disj hH_sup u v) =
      gammaMap hH_disj hH_sup (thetaMap hH_disj hH_sup hrange u) v :=
  (twist_hh_pair hH_disj hH_sup hrange u v).2

private lemma hBracket_hom_jacobi (u v w : ↥Hsub) :
    hBracket hH_disj hH_sup (thetaMap hH_disj hH_sup hrange u) (hBracket hH_disj hH_sup v w) +
      hBracket hH_disj hH_sup (thetaMap hH_disj hH_sup hrange v) (hBracket hH_disj hH_sup w u) +
      hBracket hH_disj hH_sup (thetaMap hH_disj hH_sup hrange w) (hBracket hH_disj hH_sup u v) =
      0 := by
  let hBr := hBracket hH_disj hH_sup; let θ := thetaMap hH_disj hH_sup hrange
  let γ := gammaMap hH_disj hH_sup; have hH_le := le_sup_left.trans hH_sup.le
  have term_eq (a b c : ↥Hsub) : Q.bracket (Q.twist a.1) (Q.bracket b.1 c.1) =
      (hBr (θ a) (hBr b c) : L) + (γ (θ a) (hBr b c) : L) := by
    have h01 := bracket_ideal_orth_eq_zero (I.twist_mem (hH_le a.2)) (γ b c).2
    have h02 : Q.bracket (lMap hH_disj hH_sup hrange a : L) (hBr b c : L) = 0 := by
      rw [Q.bracket_swap, bracket_ideal_orth_eq_zero (hH_le (hBr b c).2)
        (lMap hH_disj hH_sup hrange a).2, neg_zero]
    rw [bracket_hh_eq hH_disj hH_sup b c, map_add, h01, add_zero,
      twist_h_eq hH_disj hH_sup hrange a, map_add, LinearMap.add_apply, h02, add_zero,
      bracket_hh_eq hH_disj hH_sup]
  refine (eq_of_hsub_add_orth hH_disj (h₂ := 0)
    (α₁ := γ (θ u) (hBr v w) + γ (θ v) (hBr w u) + γ (θ w) (hBr u v)) (α₂ := 0) ?_).1
  have hj := Q.hom_jacobi u.1 v.1 w.1; rw [term_eq u v w, term_eq v w u, term_eq w u v] at hj
  simp only [AddMemClass.coe_add, ZeroMemClass.coe_zero, add_zero]; rw [← hj]; abel

/-- Lemma `\ref{h is cuadratica}`: quadratic Hom-Lie algebra `(Hsub, [·, ·]_h, Θ, B_h)`. -/
noncomputable def hQuadraticAlgebra [FiniteDimensional K L] :
    HomLie.QuadraticAlgebra K ↥Hsub where
  bracket := hBracket hH_disj hH_sup; twist := thetaMap hH_disj hH_sup hrange
  bracket_self' u := by simp only [hBracket_apply, Q.bracket_self]; exact map_zero _
  hom_jacobi' := hBracket_hom_jacobi hH_disj hH_sup hrange; metric := hMetric Q Hsub
  metric_isSymm' := ⟨fun u v ↦ by simp only [hMetric_apply]; exact Q.metric_symm u.1 v.1⟩
  metric_nondegenerate' := by
    have hcomp := isCompl_orthogonal_of_compl_ideal_orthogonal
      (le_sup_left.trans hH_sup.le) hH_disj hH_sup
    have hsep : (hMetric Q Hsub).SeparatingLeft := fun u hu ↦ Subtype.ext
      (Q.metric_nondegenerate.1 u.1 fun z ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
          (show z ∈ Hsub ⊔ Q.metric.orthogonal Hsub by rw [hcomp.sup_eq_top]; trivial)
        rw [map_add, show Q.metric u.1 a = 0 by simpa [hMetric_apply] using hu ⟨a, ha⟩,
          (LinearMap.BilinForm.mem_orthogonal_iff.mp hb) u.1 u.2, add_zero])
    exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
      rw [hMetric_apply, Q.metric_symm]; simpa [hMetric_apply] using hv u⟩
  metric_invariant' u v w := by
    have h1 := Q.metric_invariant u.1 v.1 w.1
    rw [bracket_hh_eq hH_disj hH_sup u v, bracket_hh_eq hH_disj hH_sup v w, map_add,
      LinearMap.add_apply, map_add, metric_orth_h hH_sup, metric_h_orth hH_sup, add_zero,
      add_zero] at h1
    simpa only [hMetric_apply] using h1
  twist_isSelfAdjoint' u v := by
    have h1 := Q.twist_isSelfAdjoint u.1 v.1
    rw [twist_h_eq hH_disj hH_sup hrange u, twist_h_eq hH_disj hH_sup hrange v, map_add,
      LinearMap.add_apply, map_add, metric_orth_h hH_sup, metric_h_orth hH_sup, add_zero,
      add_zero] at h1
    simpa only [hMetric_apply] using h1

@[simp] theorem hQuadraticAlgebra_bracket [FiniteDimensional K L] :
    (hQuadraticAlgebra hH_disj hH_sup hrange).bracket = hBracket hH_disj hH_sup := by rfl
@[simp] theorem hQuadraticAlgebra_twist [FiniteDimensional K L] :
    (hQuadraticAlgebra hH_disj hH_sup hrange).twist = thetaMap hH_disj hH_sup hrange := by rfl
@[simp] theorem hQuadraticAlgebra_metric [FiniteDimensional K L] :
    (hQuadraticAlgebra hH_disj hH_sup hrange).metric = hMetric Q Hsub := by rfl
theorem hQuadraticAlgebra_isCentroidTwist [FiniteDimensional K L]
    [HomLie.IsCentroidTwist Q.toAlgebra] :
    HomLie.IsCentroidTwist (hQuadraticAlgebra hH_disj hH_sup hrange).toAlgebra :=
  ⟨fun u v ↦ theta_bracket_h hH_disj hH_sup hrange u v⟩

theorem hQuadraticAlgebra_twist_isNilpotent [FiniteDimensional K L] (hNil : IsNilpotent Q.twist) :
    IsNilpotent (hQuadraticAlgebra hH_disj hH_sup hrange).twist := by
  let θ := thetaMap hH_disj hH_sup hrange
  have hpow (n : ℕ) (u : ↥Hsub) : ∃ α ∈ (Ideal.orthogonal Q I).toSubmodule,
      (Q.twist ^ n) u.1 = ((θ ^ n) u).1 + α := by
    induction n with
    | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | succ n ih =>
      obtain ⟨α, hα, ih_u⟩ := ih
      refine ⟨(lMap hH_disj hH_sup hrange ((θ ^ n) u)).1, (lMap hH_disj hH_sup hrange _).2, ?_⟩
      rw [pow_succ', mul_apply_eq_comp, ih_u, map_add, twist_orth_eq_zero hrange ⟨α, hα⟩,
        add_zero, twist_h_eq hH_disj hH_sup hrange, pow_succ', mul_apply_eq_comp]
  obtain ⟨n, hn⟩ := hNil; refine ⟨n, ?_⟩; ext u
  obtain ⟨α, hα, hu⟩ := hpow n u; rw [hn, LinearMap.zero_apply] at hu
  rw [hQuadraticAlgebra_twist, LinearMap.zero_apply, ZeroMemClass.coe_zero]
  exact (Submodule.mem_bot K).mp (hH_disj.le_bot ⟨((θ ^ n) u).2,
    (eq_neg_of_add_eq_zero_left hu.symm) ▸ neg_mem hα⟩)

end HQuadratic

section EquivarianceAndClaims
variable (hrange : LinearMap.range Q.twist ≤ I.toSubmodule)

/-- Component equivalence of `T([x, u]) = [T(x), u] = [x, T(u)]` yielding `\eqref{T3}`/`(B)`
and `\eqref{T4}` (`main.tex:560-564`). -/
theorem twist_sh_iff (x : ↥S) (u : ↥Hsub) :
    (Q.twist (Q.bracket x.1 u.1) = Q.bracket (Q.twist x.1) u.1 ∧
      Q.bracket (Q.twist x.1) u.1 = Q.bracket x.1 (Q.twist u.1)) ↔
    ((thetaMap hH_disj hH_sup hrange (rhoMap hH_disj hH_sup x u) =
        hBracket hH_disj hH_sup (phiMap hH_disj hH_sup hrange x) u ∧
      hBracket hH_disj hH_sup (phiMap hH_disj hH_sup hrange x) u =
        rhoMap hH_disj hH_sup x (thetaMap hH_disj hH_sup hrange u)) ∧
     (lMap hH_disj hH_sup hrange (rhoMap hH_disj hH_sup x u) =
        gammaMap hH_disj hH_sup (phiMap hH_disj hH_sup hrange x) u ∧
      gammaMap hH_disj hH_sup (phiMap hH_disj hH_sup hrange x) u =
        tauMap hH_disj hH_sup x (thetaMap hH_disj hH_sup hrange u) +
          sigmaMap Q I S x (lMap hH_disj hH_sup hrange u))) := by
  let θ := thetaMap hH_disj hH_sup hrange; let L' := lMap hH_disj hH_sup hrange
  let ρ := rhoMap (S := S) hH_disj hH_sup; let τ := tauMap (S := S) hH_disj hH_sup
  let φ := phiMap (S := S) hH_disj hH_sup hrange
  let vφ := varphiMap (S := S) hH_disj hH_sup hrange
  let hBr := hBracket hH_disj hH_sup; let γ := gammaMap hH_disj hH_sup; let σ := sigmaMap Q I S
  have h1 : Q.twist (Q.bracket x.1 u.1) = (θ (ρ x u) : L) + (L' (ρ x u) : L) := by
    rw [bracket_sh_eq hH_disj hH_sup, map_add, twist_orth_eq_zero hrange, add_zero,
      twist_h_eq hH_disj hH_sup hrange]
  have h2 : Q.bracket (Q.twist x.1) u.1 = (hBr (φ x) u : L) + (γ (φ x) u : L) := by
    have h0 : Q.bracket (vφ x : L) u.1 = 0 := by
      rw [Q.bracket_swap, bracket_hI_eq_zero (le_sup_left.trans hH_sup.le) u.2 (vφ x).2, neg_zero]
    rw [twist_s_eq hH_disj hH_sup hrange, map_add, LinearMap.add_apply, h0, add_zero,
      bracket_hh_eq hH_disj hH_sup]
  have h3 : Q.bracket x.1 (Q.twist u.1) =
      (ρ x (θ u) : L) + ((τ x (θ u) + σ x (L' u) : ↥(Ideal.orthogonal Q I).toSubmodule) : L) := by
    rw [twist_h_eq hH_disj hH_sup hrange, map_add, bracket_sh_eq hH_disj hH_sup, bracket_sI_eq,
      AddMemClass.coe_add, add_assoc]
  exact ⟨fun ⟨ha, hb⟩ ↦ by
      have pa := eq_of_hsub_add_orth hH_disj (h1.symm.trans (ha.trans h2))
      have pb := eq_of_hsub_add_orth hH_disj (h2.symm.trans (hb.trans h3))
      exact ⟨⟨pa.1, pb.1⟩, ⟨pa.2, pb.2⟩⟩,
    fun ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩ ↦ ⟨by rw [h1, h2, ha1, ha2], by rw [h2, h3, hb1, hb2]⟩⟩

theorem theta_rho_eq [HomLie.IsCentroidTwist Q.toAlgebra] (x : ↥S) (u : ↥Hsub) :
    thetaMap hH_disj hH_sup hrange (rhoMap hH_disj hH_sup x u) =
      hBracket hH_disj hH_sup (phiMap hH_disj hH_sup hrange x) u :=
  ((twist_sh_iff hH_disj hH_sup hrange x u).mp
    ⟨Q.twist_bracket_left x.1 u.1, Q.bracket_twist_left_eq_right x.1 u.1⟩).1.1
theorem rho_theta_eq [HomLie.IsCentroidTwist Q.toAlgebra] (x : ↥S) (u : ↥Hsub) :
    rhoMap hH_disj hH_sup x (thetaMap hH_disj hH_sup hrange u) =
      hBracket hH_disj hH_sup (phiMap hH_disj hH_sup hrange x) u :=
  ((twist_sh_iff hH_disj hH_sup hrange x u).mp
    ⟨Q.twist_bracket_left x.1 u.1, Q.bracket_twist_left_eq_right x.1 u.1⟩).1.2.symm
/-- Identity `\eqref{T3}` (**B**): `Θ ∘ ρ(x) = ρ(x) ∘ Θ`. -/
theorem theta_comp_rho [HomLie.IsCentroidTwist Q.toAlgebra] (x : ↥S) :
    thetaMap hH_disj hH_sup hrange ∘ₗ rhoMap hH_disj hH_sup x =
      rhoMap hH_disj hH_sup x ∘ₗ thetaMap hH_disj hH_sup hrange :=
  LinearMap.ext fun u ↦ by simp only [LinearMap.coe_comp, Function.comp_apply,
    theta_rho_eq hH_disj hH_sup hrange, rho_theta_eq hH_disj hH_sup hrange]
theorem theta_comp_rho_eq_ad [HomLie.IsCentroidTwist Q.toAlgebra] (x : ↥S) :
    thetaMap hH_disj hH_sup hrange ∘ₗ rhoMap hH_disj hH_sup x =
      hBracket hH_disj hH_sup (phiMap hH_disj hH_sup hrange x) :=
  LinearMap.ext fun u ↦ theta_rho_eq hH_disj hH_sup hrange x u
theorem lMap_rho_eq_gamma [HomLie.IsCentroidTwist Q.toAlgebra] (x : ↥S) (u : ↥Hsub) :
    lMap hH_disj hH_sup hrange (rhoMap hH_disj hH_sup x u) =
      gammaMap hH_disj hH_sup (phiMap hH_disj hH_sup hrange x) u :=
  ((twist_sh_iff hH_disj hH_sup hrange x u).mp
    ⟨Q.twist_bracket_left x.1 u.1, Q.bracket_twist_left_eq_right x.1 u.1⟩).2.1
theorem gamma_phi_eq_tau_add_sigma [HomLie.IsCentroidTwist Q.toAlgebra] (x : ↥S) (u : ↥Hsub) :
    gammaMap hH_disj hH_sup (phiMap hH_disj hH_sup hrange x) u =
      tauMap hH_disj hH_sup x (thetaMap hH_disj hH_sup hrange u) +
        sigmaMap Q I S x (lMap hH_disj hH_sup hrange u) :=
  ((twist_sh_iff hH_disj hH_sup hrange x u).mp
    ⟨Q.twist_bracket_left x.1 u.1, Q.bracket_twist_left_eq_right x.1 u.1⟩).2.2

section DualClaims
variable (hS_le : S ≤ Q.metric.orthogonal Hsub)
variable (hS_disj : Disjoint S (Ideal.orthogonal Q I).toSubmodule)
variable (hS_sup : S ⊔ (Ideal.orthogonal Q I).toSubmodule = Q.metric.orthogonal Hsub)

private lemma tauMap_eq_zero_of_metric_twist [FiniteDimensional K L]
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule)
    (hTΛ : ∀ x y : ↥S, Q.twist (((S.prodEquivOfIsCompl I.toSubmodule
      (isCompl_S_I hH_disj hH_sup hS_le hS_disj hS_sup)).symm (Q.bracket x.1 y.1)).2 : L) = 0)
    (x : ↥S) (u : ↥Hsub) (z : L) (hz : ∀ a : ↥Hsub, Q.metric a.1 u.1 = Q.metric a.1 (Q.twist z)) :
    tauMap hH_disj hH_sup x u = 0 := by
  apply (xiEquiv hH_disj hH_sup hS_le hS_disj hS_sup).injective; rw [map_zero]; ext y
  rw [← tauXi_apply_eq, tauXi_apply, hMetric_apply, LinearMap.zero_apply, hz,
    ← Q.twist_isSelfAdjoint, twist_lambda_eq_zero hH_disj hH_sup _ hrange hTΛ x y,
    map_zero, LinearMap.zero_apply, neg_zero]
/-- Claim `\ref{tau y T_h}`: `τ(x)(Θ(u)) = 0` for all `x ∈ S` and `u ∈ Hsub`. -/
theorem claim_tau_theta [FiniteDimensional K L]
    (hTΛ : ∀ x y : ↥S, Q.twist (((S.prodEquivOfIsCompl I.toSubmodule
      (isCompl_S_I hH_disj hH_sup hS_le hS_disj hS_sup)).symm (Q.bracket x.1 y.1)).2 : L) = 0)
    (x : ↥S) (u : ↥Hsub) : tauMap hH_disj hH_sup x (thetaMap hH_disj hH_sup hrange u) = 0 :=
  tauMap_eq_zero_of_metric_twist hH_disj hH_sup hS_le hS_disj hS_sup hrange hTΛ x _ u.1 fun a ↦ by
    rw [twist_h_eq hH_disj hH_sup hrange u, map_add, metric_h_orth hH_sup, add_zero]
/-- Simplified `\eqref{T4-1}`: `L(ρ(x)(u)) = σ(x)(L(u))`. -/
theorem lMap_rho_eq [FiniteDimensional K L] [HomLie.IsCentroidTwist Q.toAlgebra]
    (hTΛ : ∀ x y : ↥S, Q.twist (((S.prodEquivOfIsCompl I.toSubmodule
      (isCompl_S_I hH_disj hH_sup hS_le hS_disj hS_sup)).symm (Q.bracket x.1 y.1)).2 : L) = 0)
    (x : ↥S) (u : ↥Hsub) : lMap hH_disj hH_sup hrange (rhoMap hH_disj hH_sup x u) =
      sigmaMap Q I S x (lMap hH_disj hH_sup hrange u) := by
  rw [lMap_rho_eq_gamma hH_disj hH_sup hrange, gamma_phi_eq_tau_add_sigma hH_disj hH_sup hrange,
    claim_tau_theta hH_disj hH_sup hrange hS_le hS_disj hS_sup hTΛ, zero_add]
/-- Simplified `\eqref{T4-1}`: `γ(φ(x), u) = σ(x)(L(u))`. -/
theorem gamma_phi_eq [FiniteDimensional K L] [HomLie.IsCentroidTwist Q.toAlgebra]
    (hTΛ : ∀ x y : ↥S, Q.twist (((S.prodEquivOfIsCompl I.toSubmodule
      (isCompl_S_I hH_disj hH_sup hS_le hS_disj hS_sup)).symm (Q.bracket x.1 y.1)).2 : L) = 0)
    (x : ↥S) (u : ↥Hsub) : gammaMap hH_disj hH_sup (phiMap hH_disj hH_sup hrange x) u =
      sigmaMap Q I S x (lMap hH_disj hH_sup hrange u) := by
  rw [← lMap_rho_eq_gamma hH_disj hH_sup hrange,
    lMap_rho_eq hH_disj hH_sup hrange hS_le hS_disj hS_sup hTΛ]
end DualClaims

/-- Component equivalence of `T([x, y]) = [T(x), y] = [x, T(y)]` yielding `\eqref{T5}`/`(C)`
and `\eqref{T6}` (`main.tex:586-590`). -/
theorem twist_ss_iff (hS_comp : IsCompl S I.toSubmodule)
    (hTΛ : ∀ x y : ↥S,
      Q.twist (((S.prodEquivOfIsCompl I.toSubmodule hS_comp).symm (Q.bracket x.1 y.1)).2 : L) = 0)
    (x y : ↥S) :
    (Q.twist (Q.bracket x.1 y.1) = Q.bracket (Q.twist x.1) y.1 ∧
      Q.bracket (Q.twist x.1) y.1 = Q.bracket x.1 (Q.twist y.1)) ↔
    ((phiMap hH_disj hH_sup hrange (sBracket hS_comp x y) =
        -rhoMap hH_disj hH_sup y (phiMap hH_disj hH_sup hrange x) ∧
      -rhoMap hH_disj hH_sup y (phiMap hH_disj hH_sup hrange x) =
        rhoMap hH_disj hH_sup x (phiMap hH_disj hH_sup hrange y)) ∧
     (varphiMap hH_disj hH_sup hrange (sBracket hS_comp x y) =
        -(tauMap hH_disj hH_sup y (phiMap hH_disj hH_sup hrange x) +
          sigmaMap Q I S y (varphiMap hH_disj hH_sup hrange x)) ∧
      -(tauMap hH_disj hH_sup y (phiMap hH_disj hH_sup hrange x) +
          sigmaMap Q I S y (varphiMap hH_disj hH_sup hrange x)) =
        tauMap hH_disj hH_sup x (phiMap hH_disj hH_sup hrange y) +
          sigmaMap Q I S x (varphiMap hH_disj hH_sup hrange y))) := by
  let φ := phiMap (S := S) hH_disj hH_sup hrange
  let vφ := varphiMap (S := S) hH_disj hH_sup hrange
  let ρ := rhoMap (S := S) hH_disj hH_sup; let τ := tauMap (S := S) hH_disj hH_sup
  let σ := sigmaMap Q I S; let sBr := sBracket hS_comp
  have h1 : Q.twist (Q.bracket x.1 y.1) = (φ (sBr x y) : L) + (vφ (sBr x y) : L) := by
    rw [bracket_ss_eq hH_disj hH_sup hS_comp]; simp only [map_add,
      twist_lambda_eq_zero hH_disj hH_sup hS_comp hrange hTΛ, twist_orth_eq_zero hrange, add_zero]
    exact twist_s_eq hH_disj hH_sup hrange (sBr x y)
  have h2 : Q.bracket (Q.twist x.1) y.1 = ((-ρ y (φ x) : ↥Hsub) : L) +
      ((-(τ y (φ x) + σ y (vφ x)) : ↥(Ideal.orthogonal Q I).toSubmodule) : L) := by
    rw [Q.bracket_swap, twist_s_eq hH_disj hH_sup hrange, map_add, bracket_sh_eq hH_disj hH_sup,
      bracket_sI_eq, NegMemClass.coe_neg, NegMemClass.coe_neg, AddMemClass.coe_add]; abel
  have h3 : Q.bracket x.1 (Q.twist y.1) =
      (ρ x (φ y) : L) + ((τ x (φ y) + σ x (vφ y) : ↥(Ideal.orthogonal Q I).toSubmodule) : L) := by
    rw [twist_s_eq hH_disj hH_sup hrange, map_add, bracket_sh_eq hH_disj hH_sup, bracket_sI_eq,
      AddMemClass.coe_add, add_assoc]
  exact ⟨fun ⟨ha, hb⟩ ↦ by
      have pa := eq_of_hsub_add_orth hH_disj (h1.symm.trans (ha.trans h2))
      have pb := eq_of_hsub_add_orth hH_disj (h2.symm.trans (hb.trans h3))
      exact ⟨⟨pa.1, pb.1⟩, ⟨pa.2, pb.2⟩⟩,
    fun ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩ ↦ ⟨by rw [h1, h2, ha1, ha2], by rw [h2, h3, hb1, hb2]⟩⟩

/-- Identity `\eqref{T5}` (**C**): `φ([x, y]_s) = ρ(x)(φ(y))`. -/
theorem phi_bracket_s [HomLie.IsCentroidTwist Q.toAlgebra] (hS_comp : IsCompl S I.toSubmodule)
    (hTΛ : ∀ x y : ↥S, Q.twist
      (((S.prodEquivOfIsCompl I.toSubmodule hS_comp).symm (Q.bracket x.1 y.1)).2 : L) = 0)
    (x y : ↥S) : phiMap hH_disj hH_sup hrange (sBracket hS_comp x y) =
      rhoMap hH_disj hH_sup x (phiMap hH_disj hH_sup hrange y) :=
  let h := (twist_ss_iff hH_disj hH_sup hrange hS_comp hTΛ x y).mp
    ⟨Q.twist_bracket_left x.1 y.1, Q.bracket_twist_left_eq_right x.1 y.1⟩
  h.1.1.trans h.1.2
theorem phi_bracket_s_neg [HomLie.IsCentroidTwist Q.toAlgebra] (hS_comp : IsCompl S I.toSubmodule)
    (hTΛ : ∀ x y : ↥S, Q.twist
      (((S.prodEquivOfIsCompl I.toSubmodule hS_comp).symm (Q.bracket x.1 y.1)).2 : L) = 0)
    (x y : ↥S) : phiMap hH_disj hH_sup hrange (sBracket hS_comp x y) =
      -rhoMap hH_disj hH_sup y (phiMap hH_disj hH_sup hrange x) :=
  ((twist_ss_iff hH_disj hH_sup hrange hS_comp hTΛ x y).mp
    ⟨Q.twist_bracket_left x.1 y.1, Q.bracket_twist_left_eq_right x.1 y.1⟩).1.1
theorem varphi_bracket_s_pre [HomLie.IsCentroidTwist Q.toAlgebra]
    (hS_comp : IsCompl S I.toSubmodule) (hTΛ : ∀ x y : ↥S, Q.twist
      (((S.prodEquivOfIsCompl I.toSubmodule hS_comp).symm (Q.bracket x.1 y.1)).2 : L) = 0)
    (x y : ↥S) : varphiMap hH_disj hH_sup hrange (sBracket hS_comp x y) =
      tauMap hH_disj hH_sup x (phiMap hH_disj hH_sup hrange y) +
        sigmaMap Q I S x (varphiMap hH_disj hH_sup hrange y) :=
  let h := (twist_ss_iff hH_disj hH_sup hrange hS_comp hTΛ x y).mp
    ⟨Q.twist_bracket_left x.1 y.1, Q.bracket_twist_left_eq_right x.1 y.1⟩
  h.2.1.trans h.2.2

section DualClaims2
variable (hS_le : S ≤ Q.metric.orthogonal Hsub)
variable (hS_disj : Disjoint S (Ideal.orthogonal Q I).toSubmodule)
variable (hS_sup : S ⊔ (Ideal.orthogonal Q I).toSubmodule = Q.metric.orthogonal Hsub)

/-- Claim `\ref{tau y phi}`: `τ(x)(φ(y)) = 0` for all `x, y ∈ S`. -/
theorem claim_tau_phi [FiniteDimensional K L]
    (hTΛ : ∀ x y : ↥S, Q.twist (((S.prodEquivOfIsCompl I.toSubmodule
      (isCompl_S_I hH_disj hH_sup hS_le hS_disj hS_sup)).symm (Q.bracket x.1 y.1)).2 : L) = 0)
    (x y : ↥S) : tauMap hH_disj hH_sup x (phiMap hH_disj hH_sup hrange y) = 0 :=
  tauMap_eq_zero_of_metric_twist hH_disj hH_sup hS_le hS_disj hS_sup hrange hTΛ x _ y.1 fun a ↦ by
    rw [twist_s_eq hH_disj hH_sup hrange y, map_add, metric_h_orth hH_sup, add_zero]
/-- Simplified `\eqref{P}` (**D**): `varphi([x, y]_s) = σ(x)(varphi(y))`. -/
theorem varphi_bracket_s [FiniteDimensional K L] [HomLie.IsCentroidTwist Q.toAlgebra]
    (hTΛ : ∀ x y : ↥S, Q.twist (((S.prodEquivOfIsCompl I.toSubmodule
      (isCompl_S_I hH_disj hH_sup hS_le hS_disj hS_sup)).symm (Q.bracket x.1 y.1)).2 : L) = 0)
    (x y : ↥S) :
    varphiMap hH_disj hH_sup hrange (sBracket
      (isCompl_S_I hH_disj hH_sup hS_le hS_disj hS_sup) x y) =
      sigmaMap Q I S x (varphiMap hH_disj hH_sup hrange y) := by
  rw [varphi_bracket_s_pre hH_disj hH_sup hrange _ hTΛ,
    claim_tau_phi hH_disj hH_sup hrange hS_le hS_disj hS_sup hTΛ, zero_add]
theorem lambdaMap_self (hS_comp : IsCompl S I.toSubmodule) (x : ↥S) :
    lambdaMap hH_disj hH_sup hS_comp x x = 0 := by simp [lambdaMap_apply, Q.bracket_self]
theorem tau_diag_eq_zero [FiniteDimensional K L] (x : ↥S) (u : ↥Hsub) :
    tauXi hH_disj hH_sup hS_le hS_disj hS_sup x u x = 0 := by
  rw [tauXi_apply, lambdaMap_self, map_zero, LinearMap.zero_apply, neg_zero]
end DualClaims2

theorem rhoMap_mem_skewEndSubmodule (x : ↥S) :
    rhoMap hH_disj hH_sup x ∈ skewEndSubmodule (hMetric Q Hsub) := by
  rw [mem_skewEndSubmodule]; intro u v; simp only [hMetric_apply]
  have hL : Q.metric (rhoMap hH_disj hH_sup x u : L) v.1 =
      Q.metric (Q.bracket x.1 u.1) v.1 := by
    rw [bracket_sh_eq hH_disj hH_sup, map_add, LinearMap.add_apply, metric_orth_h hH_sup,
      add_zero]
  have hR : Q.metric u.1 (rhoMap hH_disj hH_sup x v : L) = Q.metric u.1 (Q.bracket x.1 v.1) := by
    rw [bracket_sh_eq hH_disj hH_sup, map_add, metric_h_orth hH_sup, add_zero]
  rw [hL, hR, Q.metric_bracket_skew]
theorem rhoMap_mem_hQuadratic_skewEndSubmodule [FiniteDimensional K L] (x : ↥S) :
    rhoMap hH_disj hH_sup x ∈
      skewEndSubmodule (hQuadraticAlgebra hH_disj hH_sup hrange).metric := by
  rw [hQuadraticAlgebra_metric]; exact rhoMap_mem_skewEndSubmodule hH_disj hH_sup x
end EquivarianceAndClaims

section JacobiCocycles
variable (hrange : LinearMap.range Q.twist ≤ I.toSubmodule)

private lemma hom_jacobi_ss_h_eq [HomLie.IsCentroidTwist Q.toAlgebra]
    (hS_comp : IsCompl S I.toSubmodule) (hTΛ : ∀ x y : ↥S, Q.twist
      (((S.prodEquivOfIsCompl I.toSubmodule hS_comp).symm (Q.bracket x.1 y.1)).2 : L) = 0)
    (x y : ↥S) (u : ↥Hsub) :
    let ρ := rhoMap (S := S) hH_disj hH_sup; let θ := thetaMap hH_disj hH_sup hrange
    let L' := lMap hH_disj hH_sup hrange; let sBr := sBracket hS_comp
    Q.bracket (Q.twist x.1) (Q.bracket y.1 u.1) + Q.bracket (Q.twist y.1) (Q.bracket u.1 x.1) +
      Q.bracket (Q.twist u.1) (Q.bracket x.1 y.1) =
        ((ρ x (ρ y (θ u)) - ρ y (ρ x (θ u)) - ρ (sBr x y) (θ u) : ↥Hsub) : L) +
        ((L' (ρ x (ρ y u) - ρ y (ρ x u) - ρ (sBr x y) u) :
          ↥(Ideal.orthogonal Q I).toSubmodule) : L) := by
  intro ρ θ L' sBr
  have term1 (a b : ↥S) : Q.bracket (Q.twist a.1) (Q.bracket b.1 u.1) =
      (ρ a (ρ b (θ u)) : L) + (L' (ρ a (ρ b u)) : L) := by
    have h0a := bracket_ideal_orth_eq_zero (hrange ⟨a.1, rfl⟩) (tauMap hH_disj hH_sup b u).2
    have h0b : Q.bracket (varphiMap hH_disj hH_sup hrange a : L) (ρ b u : L) = 0 := by
      rw [Q.bracket_swap, bracket_hI_eq_zero (le_sup_left.trans hH_sup.le) (ρ b u).2
        (varphiMap hH_disj hH_sup hrange a).2, neg_zero]
    rw [bracket_sh_eq hH_disj hH_sup b u, map_add, h0a, add_zero,
      twist_s_eq hH_disj hH_sup hrange, map_add, LinearMap.add_apply, h0b, add_zero,
      bracket_hh_eq hH_disj hH_sup, ← rho_theta_eq hH_disj hH_sup hrange,
      theta_rho_eq hH_disj hH_sup hrange, ← rho_theta_eq hH_disj hH_sup hrange,
      ← lMap_rho_eq_gamma hH_disj hH_sup hrange]
  have term3 : Q.bracket (Q.twist u.1) (Q.bracket x.1 y.1) =
      -(ρ (sBr x y) (θ u) : L) - (L' (ρ (sBr x y) u) : L) := by
    have h0a := bracket_hI_eq_zero (le_sup_left.trans hH_sup.le) u.2
      (varphiMap hH_disj hH_sup hrange (sBr x y)).2
    rw [Q.bracket_twist_left_eq_right, bracket_ss_eq hH_disj hH_sup hS_comp x y]
    simp only [map_add, twist_lambda_eq_zero hH_disj hH_sup hS_comp hrange hTΛ,
      twist_orth_eq_zero hrange, add_zero]
    rw [twist_s_eq hH_disj hH_sup hrange, map_add, h0a, add_zero, Q.bracket_swap u.1,
      bracket_hh_eq hH_disj hH_sup, ← rho_theta_eq hH_disj hH_sup hrange,
      ← lMap_rho_eq_gamma hH_disj hH_sup hrange]; abel
  rw [term1 x y, Q.bracket_swap u.1 x.1, map_neg, term1 y x, term3]
  simp only [sub_eq_add_neg, AddMemClass.coe_add, NegMemClass.coe_neg, map_add, map_neg]; abel

/-- Lemma `\ref{ciclica 1}` (`main.tex:611-641`): equivalence of the cyclic Hom-Jacobi identity
on `(x, y, u) ∈ S × S × Hsub` with `\eqref{C1}` and `\eqref{C2}`. -/
theorem ciclica1_iff [HomLie.IsCentroidTwist Q.toAlgebra]
    (hS_comp : IsCompl S I.toSubmodule) (hTΛ : ∀ x y : ↥S, Q.twist
      (((S.prodEquivOfIsCompl I.toSubmodule hS_comp).symm (Q.bracket x.1 y.1)).2 : L) = 0)
    (x y : ↥S) (u : ↥Hsub) :
    (Q.bracket (Q.twist x.1) (Q.bracket y.1 u.1) + Q.bracket (Q.twist y.1) (Q.bracket u.1 x.1) +
      Q.bracket (Q.twist u.1) (Q.bracket x.1 y.1) = 0) ↔
    (rhoMap hH_disj hH_sup (sBracket hS_comp x y) (thetaMap hH_disj hH_sup hrange u) =
        rhoMap hH_disj hH_sup x (rhoMap hH_disj hH_sup y (thetaMap hH_disj hH_sup hrange u)) -
          rhoMap hH_disj hH_sup y (rhoMap hH_disj hH_sup x (thetaMap hH_disj hH_sup hrange u)) ∧
      rhoMap hH_disj hH_sup (sBracket hS_comp x y) u -
        rhoMap hH_disj hH_sup x (rhoMap hH_disj hH_sup y u) +
        rhoMap hH_disj hH_sup y (rhoMap hH_disj hH_sup x u) ∈
          LinearMap.ker (lMap hH_disj hH_sup hrange)) := by
  rw [hom_jacobi_ss_h_eq hH_disj hH_sup hrange hS_comp hTΛ, LinearMap.mem_ker]
  let ρ := rhoMap (S := S) hH_disj hH_sup; let θ := thetaMap hH_disj hH_sup hrange
  let L' := lMap hH_disj hH_sup hrange; let sBr := sBracket hS_comp
  refine ⟨fun h ↦ by
      have ⟨hA, hB⟩ := eq_of_hsub_add_orth hH_disj (h₂ := 0) (α₂ := 0) (h.trans (add_zero 0).symm)
      refine ⟨(sub_eq_zero.mp hA).symm, ?_⟩
      rw [show ρ (sBr x y) u - ρ x (ρ y u) + ρ y (ρ x u) =
        -(ρ x (ρ y u) - ρ y (ρ x u) - ρ (sBr x y) u) from by abel, map_neg, hB, neg_zero],
    fun ⟨hA, hB⟩ ↦ by
      rw [show ρ x (ρ y (θ u)) - ρ y (ρ x (θ u)) - ρ (sBr x y) (θ u) = 0 from by rw [hA]; abel,
        show ρ x (ρ y u) - ρ y (ρ x u) - ρ (sBr x y) u =
          -(ρ (sBr x y) u - ρ x (ρ y u) + ρ y (ρ x u)) from by abel, map_neg, hB, neg_zero]
      simp only [ZeroMemClass.coe_zero, add_zero]⟩

/-- Identity `\eqref{C1}`: `ρ([x, y]_s) ∘ Θ = ρ(x) ∘ ρ(y) ∘ Θ - ρ(y) ∘ ρ(x) ∘ Θ`. -/
theorem rho_bracket_comp_theta [HomLie.IsCentroidTwist Q.toAlgebra]
    (hS_comp : IsCompl S I.toSubmodule) (hTΛ : ∀ x y : ↥S, Q.twist
      (((S.prodEquivOfIsCompl I.toSubmodule hS_comp).symm (Q.bracket x.1 y.1)).2 : L) = 0)
    (x y : ↥S) :
    rhoMap hH_disj hH_sup (sBracket hS_comp x y) ∘ₗ thetaMap hH_disj hH_sup hrange =
      rhoMap hH_disj hH_sup x ∘ₗ rhoMap hH_disj hH_sup y ∘ₗ thetaMap hH_disj hH_sup hrange -
        rhoMap hH_disj hH_sup y ∘ₗ rhoMap hH_disj hH_sup x ∘ₗ thetaMap hH_disj hH_sup hrange :=
  LinearMap.ext fun u ↦ ((ciclica1_iff hH_disj hH_sup hrange hS_comp hTΛ x y u).mp
    (Q.hom_jacobi x.1 y.1 u.1)).1
/-- Identity `\eqref{C2}`: `ρ([x, y]_s)(u) - ρ(x)(ρ(y)(u)) + ρ(y)(ρ(x)(u)) ∈ Ker(L)`. -/
theorem rho_bracket_sub_comm_mem_ker_lMap [HomLie.IsCentroidTwist Q.toAlgebra]
    (hS_comp : IsCompl S I.toSubmodule) (hTΛ : ∀ x y : ↥S, Q.twist
      (((S.prodEquivOfIsCompl I.toSubmodule hS_comp).symm (Q.bracket x.1 y.1)).2 : L) = 0)
    (x y : ↥S) (u : ↥Hsub) :
    rhoMap hH_disj hH_sup (sBracket hS_comp x y) u -
        rhoMap hH_disj hH_sup x (rhoMap hH_disj hH_sup y u) +
        rhoMap hH_disj hH_sup y (rhoMap hH_disj hH_sup x u) ∈
      LinearMap.ker (lMap hH_disj hH_sup hrange) :=
  ((ciclica1_iff hH_disj hH_sup hrange hS_comp hTΛ x y u).mp (Q.hom_jacobi x.1 y.1 u.1)).2

private lemma hom_jacobi_s_hh_eq [HomLie.IsCentroidTwist Q.toAlgebra]
    (x : ↥S) (u v : ↥Hsub) :
    let hBr := hBracket hH_disj hH_sup; let φ := phiMap (S := S) hH_disj hH_sup hrange
    let ρ := rhoMap (S := S) hH_disj hH_sup; let L' := lMap hH_disj hH_sup hrange
    Q.bracket (Q.twist x.1) (Q.bracket u.1 v.1) + Q.bracket (Q.twist u.1) (Q.bracket v.1 x.1) +
      Q.bracket (Q.twist v.1) (Q.bracket x.1 u.1) =
        ((hBr (φ x) (hBr u v) - hBr (hBr (φ x) u) v - hBr u (hBr (φ x) v) : ↥Hsub) : L) +
        ((L' (ρ x (hBr u v) - hBr (ρ x u) v - hBr u (ρ x v)) :
          ↥(Ideal.orthogonal Q I).toSubmodule) : L) := by
  intro hBr φ ρ L'
  have h1 : Q.bracket (Q.twist x.1) (Q.bracket u.1 v.1) =
      (hBr (φ x) (hBr u v) : L) + (L' (ρ x (hBr u v)) : L) := by
    have h0a := bracket_ideal_orth_eq_zero (hrange ⟨x.1, rfl⟩) (gammaMap hH_disj hH_sup u v).2
    have h0b : Q.bracket (varphiMap hH_disj hH_sup hrange x : L) (hBr u v : L) = 0 := by
      rw [Q.bracket_swap, bracket_hI_eq_zero (le_sup_left.trans hH_sup.le) (hBr u v).2
        (varphiMap hH_disj hH_sup hrange x).2, neg_zero]
    rw [bracket_hh_eq hH_disj hH_sup u v, map_add, h0a, add_zero,
      twist_s_eq hH_disj hH_sup hrange, map_add, LinearMap.add_apply, h0b, add_zero,
      bracket_hh_eq hH_disj hH_sup, lMap_rho_eq_gamma hH_disj hH_sup hrange]
  have hgt (a b : ↥Hsub) : gammaMap hH_disj hH_sup a (thetaMap hH_disj hH_sup hrange b) =
      L' (hBr a b) := by
    rw [← neg_inj, ← gammaMap_skew, ← lMap_bracket_h hH_disj hH_sup hrange, ← map_neg,
      ← hBracket_skew]
  have hxw (a b : ↥Hsub) : Q.bracket (Q.twist a.1) (Q.bracket x.1 b.1) =
      (hBr a (hBr (φ x) b) : L) + (L' (hBr a (ρ x b)) : L) := by
    have h0a := bracket_ideal_orth_eq_zero (hrange ⟨a.1, rfl⟩) (tauMap hH_disj hH_sup x b).2
    have h0b := bracket_hI_eq_zero (le_sup_left.trans hH_sup.le) a.2 (L' (ρ x b)).2
    rw [bracket_sh_eq hH_disj hH_sup x b, map_add, h0a, add_zero, Q.bracket_twist_left_eq_right,
      twist_h_eq hH_disj hH_sup hrange, map_add, h0b, add_zero, bracket_hh_eq hH_disj hH_sup,
      hgt, theta_rho_eq hH_disj hH_sup hrange]
  rw [h1, Q.bracket_swap v.1 x.1, map_neg, hxw u v, hxw v u,
    hBracket_skew hH_disj hH_sup v (hBr (φ x) u), hBracket_skew hH_disj hH_sup v (ρ x u)]
  simp only [sub_eq_add_neg, AddMemClass.coe_add, NegMemClass.coe_neg, map_add, map_neg]; abel

/-- Lemma `\ref{ciclica 2}` (`main.tex:643-676`): equivalence of the cyclic Hom-Jacobi identity
on `(x, u, v) ∈ S × Hsub × Hsub` with `\eqref{C4}` and `\eqref{C5}`. -/
theorem ciclica2_iff [HomLie.IsCentroidTwist Q.toAlgebra] (x : ↥S) (u v : ↥Hsub) :
    (Q.bracket (Q.twist x.1) (Q.bracket u.1 v.1) + Q.bracket (Q.twist u.1) (Q.bracket v.1 x.1) +
      Q.bracket (Q.twist v.1) (Q.bracket x.1 u.1) = 0) ↔
    (hBracket hH_disj hH_sup (phiMap hH_disj hH_sup hrange x) (hBracket hH_disj hH_sup u v) =
        hBracket hH_disj hH_sup (hBracket hH_disj hH_sup (phiMap hH_disj hH_sup hrange x) u) v +
          hBracket hH_disj hH_sup u
            (hBracket hH_disj hH_sup (phiMap hH_disj hH_sup hrange x) v) ∧
      rhoMap hH_disj hH_sup x (hBracket hH_disj hH_sup u v) -
        hBracket hH_disj hH_sup (rhoMap hH_disj hH_sup x u) v -
        hBracket hH_disj hH_sup u (rhoMap hH_disj hH_sup x v) ∈
          LinearMap.ker (lMap hH_disj hH_sup hrange)) := by
  rw [hom_jacobi_s_hh_eq hH_disj hH_sup hrange, LinearMap.mem_ker]
  let hBr := hBracket hH_disj hH_sup; let φ := phiMap (S := S) hH_disj hH_sup hrange
  refine ⟨fun h ↦ by
      have ⟨hA, hB⟩ := eq_of_hsub_add_orth hH_disj (h₂ := 0) (α₂ := 0) (h.trans (add_zero 0).symm)
      exact ⟨eq_add_of_sub_eq (sub_eq_zero.mp (by rw [← hA]; abel)), hB⟩,
    fun ⟨hA, hB⟩ ↦ by
      rw [show hBr (φ x) (hBr u v) - hBr (hBr (φ x) u) v - hBr u (hBr (φ x) v) = 0 from by
        rw [hA]; abel, hB]
      simp only [ZeroMemClass.coe_zero, add_zero]⟩

/-- Identity `\eqref{C4}`: `ad_h(φ(x))` satisfies the Leibniz rule for `[·, ·]_h`. -/
theorem hBracket_phi_deriv [HomLie.IsCentroidTwist Q.toAlgebra] (x : ↥S) (u v : ↥Hsub) :
    hBracket hH_disj hH_sup (phiMap hH_disj hH_sup hrange x) (hBracket hH_disj hH_sup u v) =
      hBracket hH_disj hH_sup (hBracket hH_disj hH_sup (phiMap hH_disj hH_sup hrange x) u) v +
        hBracket hH_disj hH_sup u (hBracket hH_disj hH_sup (phiMap hH_disj hH_sup hrange x) v) :=
  ((ciclica2_iff hH_disj hH_sup hrange x u v).mp (Q.hom_jacobi x.1 u.1 v.1)).1
theorem ad_phi_mem_derSubmodule [FiniteDimensional K L] [HomLie.IsCentroidTwist Q.toAlgebra]
    (x : ↥S) : (hQuadraticAlgebra hH_disj hH_sup hrange).ad (phiMap hH_disj hH_sup hrange x) ∈
      derSubmodule (hQuadraticAlgebra hH_disj hH_sup hrange).toAlgebra := by
  simp only [mem_derSubmodule, hQuadraticAlgebra_bracket, HomLie.Algebra.ad_apply]
  exact fun u v ↦ hBracket_phi_deriv hH_disj hH_sup hrange x u v
/-- Identity `\eqref{C5}`: `ρ(x)([u, v]_h) - [ρ(x)(u), v]_h - [u, ρ(x)(v)]_h ∈ Ker(L)`. -/
theorem rho_deriv_defect_mem_ker_lMap [HomLie.IsCentroidTwist Q.toAlgebra]
    (x : ↥S) (u v : ↥Hsub) :
    rhoMap hH_disj hH_sup x (hBracket hH_disj hH_sup u v) -
        hBracket hH_disj hH_sup (rhoMap hH_disj hH_sup x u) v -
        hBracket hH_disj hH_sup u (rhoMap hH_disj hH_sup x v) ∈
      LinearMap.ker (lMap hH_disj hH_sup hrange) :=
  ((ciclica2_iff hH_disj hH_sup hrange x u v).mp (Q.hom_jacobi x.1 u.1 v.1)).2
/-- Identity `\eqref{C6}`: `ρ(x)([u, v]_h) - [ρ(x)(u), v]_h - [u, ρ(x)(v)]_h ∈ Ker(Θ)`. -/
theorem rho_deriv_defect_mem_ker_thetaMap [HomLie.IsCentroidTwist Q.toAlgebra]
    (x : ↥S) (u v : ↥Hsub) :
    rhoMap hH_disj hH_sup x (hBracket hH_disj hH_sup u v) -
        hBracket hH_disj hH_sup (rhoMap hH_disj hH_sup x u) v -
        hBracket hH_disj hH_sup u (rhoMap hH_disj hH_sup x v) ∈
      LinearMap.ker (thetaMap hH_disj hH_sup hrange) := by
  have htr (a b : ↥Hsub) : hBracket hH_disj hH_sup a (thetaMap hH_disj hH_sup hrange b) =
      thetaMap hH_disj hH_sup hrange (hBracket hH_disj hH_sup a b) := by
    rw [← neg_inj, ← hBracket_skew, ← theta_bracket_h hH_disj hH_sup hrange, ← map_neg,
      ← hBracket_skew]
  rw [LinearMap.mem_ker, map_sub, map_sub, theta_rho_eq hH_disj hH_sup hrange,
    hBracket_phi_deriv hH_disj hH_sup hrange, ← theta_rho_eq hH_disj hH_sup hrange,
    ← theta_rho_eq hH_disj hH_sup hrange, ← theta_bracket_h hH_disj hH_sup hrange, htr u _]; abel

/-- The image submodule `Im(Θ) ≤ Hsub`. -/
noncomputable def rangeTheta : Submodule K ↥Hsub :=
  LinearMap.range (thetaMap hH_disj hH_sup hrange)
@[simp] theorem mem_rangeTheta {w : ↥Hsub} :
    w ∈ rangeTheta hH_disj hH_sup hrange ↔ ∃ u : ↥Hsub, thetaMap hH_disj hH_sup hrange u = w := by
  rfl
theorem hBracket_mem_rangeTheta_of_mem_left [HomLie.IsCentroidTwist Q.toAlgebra]
    {w₁ w₂ : ↥Hsub} (hw₁ : w₁ ∈ rangeTheta hH_disj hH_sup hrange) :
    hBracket hH_disj hH_sup w₁ w₂ ∈ rangeTheta hH_disj hH_sup hrange := by
  obtain ⟨u, rfl⟩ := hw₁
  exact ⟨hBracket hH_disj hH_sup u w₂, theta_bracket_h hH_disj hH_sup hrange u w₂⟩
theorem hBracket_mem_rangeTheta_of_mem_right [HomLie.IsCentroidTwist Q.toAlgebra]
    {w₁ w₂ : ↥Hsub} (hw₂ : w₂ ∈ rangeTheta hH_disj hH_sup hrange) :
    hBracket hH_disj hH_sup w₁ w₂ ∈ rangeTheta hH_disj hH_sup hrange := by
  rw [hBracket_skew]
  exact neg_mem (hBracket_mem_rangeTheta_of_mem_left hH_disj hH_sup hrange hw₂)
theorem rhoMap_mem_rangeTheta_of_mem [HomLie.IsCentroidTwist Q.toAlgebra] (x : ↥S)
    {w : ↥Hsub} (hw : w ∈ rangeTheta hH_disj hH_sup hrange) :
    rhoMap hH_disj hH_sup x w ∈ rangeTheta hH_disj hH_sup hrange := by
  obtain ⟨u, rfl⟩ := hw; exact ⟨rhoMap hH_disj hH_sup x u,
    (theta_rho_eq hH_disj hH_sup hrange x u).trans (rho_theta_eq hH_disj hH_sup hrange x u).symm⟩

/-- Induced Hom-Lie algebra structure on `Im(Θ)`. -/
noncomputable def rangeThetaHomLie [HomLie.IsCentroidTwist Q.toAlgebra] :
    HomLie.Algebra K ↥(rangeTheta hH_disj hH_sup hrange) where
  bracket :=
    { toFun := fun a ↦
        { toFun := fun b ↦ ⟨hBracket hH_disj hH_sup a.1 b.1,
            hBracket_mem_rangeTheta_of_mem_left hH_disj hH_sup hrange a.2⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp [LinearMap.add_apply])
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp [LinearMap.smul_apply]) }
  twist := { toFun := fun a ↦ ⟨thetaMap hH_disj hH_sup hrange a.1, ⟨a.1, rfl⟩⟩
             map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
             map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  bracket_self' a := Subtype.ext (by
    change hBracket hH_disj hH_sup a.1 a.1 = 0
    simp only [hBracket_apply, Q.bracket_self]; exact map_zero (projH hH_disj hH_sup))
  hom_jacobi' a b c := Subtype.ext (hBracket_hom_jacobi hH_disj hH_sup hrange a.1 b.1 c.1)
@[simp] theorem coe_rangeThetaHomLie_bracket [HomLie.IsCentroidTwist Q.toAlgebra]
    (a b : ↥(rangeTheta hH_disj hH_sup hrange)) :
    ((rangeThetaHomLie hH_disj hH_sup hrange).bracket a b : ↥Hsub) =
      hBracket hH_disj hH_sup a.1 b.1 := by rfl
@[simp] theorem coe_rangeThetaHomLie_twist [HomLie.IsCentroidTwist Q.toAlgebra]
    (a : ↥(rangeTheta hH_disj hH_sup hrange)) :
    ((rangeThetaHomLie hH_disj hH_sup hrange).twist a : ↥Hsub) =
      thetaMap hH_disj hH_sup hrange a.1 := by rfl

/-- Equation `\eqref{viernes24}`: `ρ(x)([Θ(u), v]_h) = [ρ(x)(Θ(u)), v]_h + [Θ(u), ρ(x)(v)]_h`. -/
theorem rho_bracket_h_theta [HomLie.IsCentroidTwist Q.toAlgebra] (x : ↥S) (u v : ↥Hsub) :
    rhoMap hH_disj hH_sup x (hBracket hH_disj hH_sup (thetaMap hH_disj hH_sup hrange u) v) =
      hBracket hH_disj hH_sup (rhoMap hH_disj hH_sup x (thetaMap hH_disj hH_sup hrange u)) v +
        hBracket hH_disj hH_sup
          (thetaMap hH_disj hH_sup hrange u) (rhoMap hH_disj hH_sup x v) := by
  have h := LinearMap.mem_ker.mp (rho_deriv_defect_mem_ker_thetaMap hH_disj hH_sup hrange x u v)
  rw [map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add] at h
  rw [theta_rho_eq hH_disj hH_sup hrange, ← rho_theta_eq hH_disj hH_sup hrange,
    theta_bracket_h hH_disj hH_sup hrange, theta_bracket_h hH_disj hH_sup hrange,
    theta_bracket_h hH_disj hH_sup hrange, theta_rho_eq hH_disj hH_sup hrange,
    ← rho_theta_eq hH_disj hH_sup hrange] at h; rw [h, add_comm]

/-- Lemma `\ref{Im T}` (linear map `ρ' : S → HomLieDerivation Im(Θ)`). -/
noncomputable def rhoRangeThetaMap [HomLie.IsCentroidTwist Q.toAlgebra] :
    ↥S →ₗ[K] HomLieDerivation (rangeThetaHomLie hH_disj hH_sup hrange) where
  toFun x :=
    { toFun := fun w ↦ ⟨rhoMap hH_disj hH_sup x w.1,
        rhoMap_mem_rangeTheta_of_mem hH_disj hH_sup hrange x w.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      leibniz' := fun a b ↦ Subtype.ext (by
        obtain ⟨u, hu⟩ := a.2
        change rhoMap hH_disj hH_sup x (hBracket hH_disj hH_sup a.1 b.1) =
          hBracket hH_disj hH_sup (rhoMap hH_disj hH_sup x a.1) b.1 +
            hBracket hH_disj hH_sup a.1 (rhoMap hH_disj hH_sup x b.1)
        rw [← hu]; exact rho_bracket_h_theta hH_disj hH_sup hrange x u b.1) }
  map_add' _ _ := HomLieDerivation.ext fun w ↦ Subtype.ext (by
    change rhoMap hH_disj hH_sup (_ + _) w.1 = rhoMap hH_disj hH_sup _ w.1 +
      rhoMap hH_disj hH_sup _ w.1; simp only [map_add, LinearMap.add_apply])
  map_smul' _ _ := HomLieDerivation.ext fun w ↦ Subtype.ext (by
    change rhoMap hH_disj hH_sup (_ • _) w.1 = _ • rhoMap hH_disj hH_sup _ w.1
    simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply])
@[simp] theorem rhoRangeThetaMap_apply [HomLie.IsCentroidTwist Q.toAlgebra] (x : ↥S)
    (w : ↥(rangeTheta hH_disj hH_sup hrange)) :
    ((rhoRangeThetaMap hH_disj hH_sup hrange x w :
      ↥(rangeTheta hH_disj hH_sup hrange)) : ↥Hsub) = rhoMap hH_disj hH_sup x w.1 := by rfl
theorem rhoRangeThetaMap_mem_derSubmodule [HomLie.IsCentroidTwist Q.toAlgebra] (x : ↥S) :
    (rhoRangeThetaMap hH_disj hH_sup hrange x).toLinearMap ∈
      derSubmodule (rangeThetaHomLie hH_disj hH_sup hrange) :=
  mem_derSubmodule.mpr fun a b ↦ (rhoRangeThetaMap hH_disj hH_sup hrange x).map_bracket a b
theorem rhoRangeThetaMap_bracket [HomLie.IsCentroidTwist Q.toAlgebra]
    (hS_comp : IsCompl S I.toSubmodule) (hTΛ : ∀ x y : ↥S, Q.twist
      (((S.prodEquivOfIsCompl I.toSubmodule hS_comp).symm (Q.bracket x.1 y.1)).2 : L) = 0)
    (x y : ↥S) :
    rhoRangeThetaMap hH_disj hH_sup hrange (sBracket hS_comp x y) =
      ⁅rhoRangeThetaMap hH_disj hH_sup hrange x, rhoRangeThetaMap hH_disj hH_sup hrange y⁆ := by
  apply HomLieDerivation.ext; intro w; apply Subtype.ext; obtain ⟨u, hu⟩ := w.2
  simp only [HomLieDerivation.lie_apply, Submodule.coe_sub, rhoRangeThetaMap_apply, ← hu]
  exact LinearMap.congr_fun (rho_bracket_comp_theta hH_disj hH_sup hrange hS_comp hTΛ x y) u

/-- Lemma `\ref{Im T}`: Lie algebra representation
`ρ' : SLie →ₗ⁅K⁆ HomLieDerivation (rangeThetaHomLie ...)`. -/
noncomputable def rhoRangeThetaLieHom [HomLie.IsCentroidTwist Q.toAlgebra]
    (hS_comp : IsCompl S I.toSubmodule) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (hTΛ : ∀ x y : ↥S, Q.twist
      (((S.prodEquivOfIsCompl I.toSubmodule hS_comp).symm (Q.bracket x.1 y.1)).2 : L) = 0) :
    SLie hS_comp hker →ₗ⁅K⁆ HomLieDerivation (rangeThetaHomLie hH_disj hH_sup hrange) :=
  { (rhoRangeThetaMap hH_disj hH_sup hrange).comp LieOfJacobi.linearEquiv.toLinearMap with
    map_lie' := fun {x y} ↦ by
      simp only [LinearMap.toFun_eq_coe, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, LieOfJacobi.linearEquiv_apply, LieOfJacobi.val_lie, sHomLie_bracket]
      exact rhoRangeThetaMap_bracket hH_disj hH_sup hrange hS_comp hTΛ x.val y.val }
@[simp] theorem rhoRangeThetaLieHom_apply [HomLie.IsCentroidTwist Q.toAlgebra]
    (hS_comp : IsCompl S I.toSubmodule) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (hTΛ : ∀ x y : ↥S, Q.twist
      (((S.prodEquivOfIsCompl I.toSubmodule hS_comp).symm (Q.bracket x.1 y.1)).2 : L) = 0)
    (x : SLie hS_comp hker) :
    rhoRangeThetaLieHom hH_disj hH_sup hrange hS_comp hker hTΛ x =
      rhoRangeThetaMap hH_disj hH_sup hrange x.val := by
  change (rhoRangeThetaMap hH_disj hH_sup hrange) (LieOfJacobi.linearEquiv x) = _
  rw [LieOfJacobi.linearEquiv_apply]

end JacobiCocycles
end
end Decomp
end Papers.arxiv_2409_04546
