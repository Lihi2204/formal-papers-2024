module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid R. Asadi, Eric Culf, Alex May, "Rank
   lower bounds on non-local quantum computation", arXiv:2402.18647,
   https://arxiv.org/abs/2402.18647. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18647.NLQC

/-!
# Explicit 0-error teleportation $f$-routing protocol

Constructs an explicit `(0, 0)`-diamond-correct one-round teleportation protocol for any Boolean
function `f : X × Y → Bool` on a finite domain `X`, establishing unconditional non-vacuity of the
`f`-routing entanglement cost infima (`fRoutingCostZero`, `fRoutingCostOne`, `fRoutingCostPerfect`).

## Main definitions

* `Papers.arxiv_2402_18647.teleportFRoutingProtocol`: explicit one-round teleportation protocol
  using `|X|` Bell pairs (`maxEntangled (X → Bool)`).

## Main results

* `Papers.arxiv_2402_18647.isFRoutingDiamondCorrect_teleport`: exact `(0, 0)` diamond-norm
  correctness of `teleportFRoutingProtocol f`.
* `Papers.arxiv_2402_18647.exists_fRoutingCorrect_zero_zero`: every Boolean function on finite `X`
  admits a `(0, 0)`-correct qubit `f`-routing protocol.
-/

public section

namespace Papers.arxiv_2402_18647

open Matrix Cslib.Quantum Finset QuantumChannel
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

/-! ### Explicit 0-error teleportation protocol (non-vacuity of `fRoutingCost`) -/

section TeleportationProtocol

/-- Sign `(-1)^(b ∧ q)` as a complex number. -/
private def phaseBit (b q : Bool) : ℂ :=
  if b && q then -1 else 1

private theorem star_phaseBit (b q : Bool) : star (phaseBit b q) = phaseBit b q := by
  cases b <;> cases q <;> simp [phaseBit]

private theorem phaseBit_mul_self (b q : Bool) : phaseBit b q * phaseBit b q = 1 := by
  cases b <;> cases q <;> simp [phaseBit]

private theorem sum_phaseBit_mul (q q' : Bool) :
    ∑ b : Bool, phaseBit b q * phaseBit b q' = if q = q' then 2 else 0 := by
  cases q <;> cases q' <;> norm_num [phaseBit]

/-- Explicit 0-error teleportation `f`-routing protocol for any Boolean function `f : X × Y → Bool`
on finite `X` (`Type`), using `|X|` Bell pairs (`maxEntangled (X → Bool)`). -/
noncomputable def teleportFRoutingProtocol {X Y : Type} [Fintype X] [DecidableEq X]
    (f : X × Y → Bool) : NLQCProtocol X Y Bool where
  L := X → Bool
  R_E := X → Bool
  M₀ := Bool × Bool × (X → Bool)
  M₀' := Bool × Bool
  M₁ := X → Bool
  M₁' := X → Bool
  resource := maxEntangled (X → Bool)
  resource_norm := norm_maxEntangled
  alice x :=
    let V : Matrix ((Bool × Bool × (X → Bool)) × (Bool × Bool)) (Bool × (X → Bool)) ℂ :=
      Matrix.of fun out inp =>
        if out.1.1 = xor inp.1 (inp.2 x) ∧ out.2.1 = xor inp.1 (inp.2 x) ∧
            out.1.2.1 = out.2.2 ∧ out.1.2.2 = Function.update inp.2 x false then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * phaseBit out.2.2 inp.1
        else 0
    ofIsometry V <| by
      ext ⟨q₁, u₁⟩ ⟨q₂, u₂⟩
      simp only [Matrix.mul_apply, conjTranspose_apply, V, of_apply, Matrix.one_apply,
        Prod.mk.injEq, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (xor q₁ (u₁ x))]
      · have hstep : ∀ b : Bool,
            ∑ u' : X → Bool, ∑ a' : Bool, ∑ b' : Bool,
              star (if xor q₁ (u₁ x) = xor q₁ (u₁ x) ∧ a' = xor q₁ (u₁ x) ∧ b = b' ∧
                u' = Function.update u₁ x false then
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * phaseBit b' q₁ else 0) *
              (if xor q₁ (u₁ x) = xor q₂ (u₂ x) ∧ a' = xor q₂ (u₂ x) ∧ b = b' ∧
                u' = Function.update u₂ x false then
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * phaseBit b' q₂ else 0) =
            if xor q₁ (u₁ x) = xor q₂ (u₂ x) ∧
                Function.update u₁ x false = Function.update u₂ x false then
              (2 : ℂ)⁻¹ * (phaseBit b q₁ * phaseBit b q₂)
            else 0 := fun b => by
          rw [Finset.sum_eq_single (Function.update u₁ x false)]
          · rw [Finset.sum_eq_single (xor q₁ (u₁ x))]
            · rw [Finset.sum_eq_single b]
              · by_cases hcond : xor q₁ (u₁ x) = xor q₂ (u₂ x) ∧
                    Function.update u₁ x false = Function.update u₂ x false
                · simp only [hcond.1, hcond.2, and_self, ↓reduceIte,
                    star_mul', RCLike.star_def, Complex.conj_ofReal, star_phaseBit]
                  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
                      (2 : ℂ)⁻¹ := by
                    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
                      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
                    rw [← Complex.ofReal_mul, h2]; push_cast; rfl
                  calc
                    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * phaseBit b q₁ *
                        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * phaseBit b q₂)
                        = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                            (phaseBit b q₁ * phaseBit b q₂) := by ring
                    _ = (2 : ℂ)⁻¹ * (phaseBit b q₁ * phaseBit b q₂) := by rw [hsq]
                · simp [hcond]
              · intro b' _ hb'; simp [Ne.symm hb']
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro a' _ ha'; simp [ha']
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro u' _ hu'; simp [hu']
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        refine (Finset.sum_congr rfl fun b _ => hstep b).trans ?_
        by_cases hcond : xor q₁ (u₁ x) = xor q₂ (u₂ x) ∧
            Function.update u₁ x false = Function.update u₂ x false
        · have heq_iff : (q₁ = q₂ ∧ u₁ = u₂) ↔ q₁ = q₂ := by
            refine ⟨fun h => h.1, fun hq => ⟨hq, ?_⟩⟩
            funext z
            by_cases hz : z = x
            · subst hz; subst hq
              have hx := hcond.1
              revert hx
              cases q₁ <;> cases u₁ z <;> cases u₂ z <;> decide
            · simpa [hz] using congrFun hcond.2 z
          simp only [hcond, heq_iff, Fintype.sum_bool]
          cases q₁ <;> cases q₂ <;> norm_num [phaseBit]
        · have hnot : ¬(q₁ = q₂ ∧ u₁ = u₂) := by
            rintro ⟨rfl, rfl⟩; exact hcond ⟨rfl, rfl⟩
          simp [hcond, hnot]
      · intro a _ ha; simp [ha]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  bob y :=
    let W : Matrix ((X → Bool) × (X → Bool)) (X → Bool) ℂ :=
      Matrix.of fun out v =>
        if out.1 = (fun x' => if f (x', y) then false else v x') ∧
            out.2 = (fun x' => if f (x', y) then v x' else false) then 1 else 0
    ofIsometry W <| by
      ext v₁ v₂
      simp only [Matrix.mul_apply, conjTranspose_apply, W, of_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      let g0 (v : X → Bool) : X → Bool := fun x' => if f (x', y) then false else v x'
      let g1 (v : X → Bool) : X → Bool := fun x' => if f (x', y) then v x' else false
      change ∑ o₁ : X → Bool, ∑ o₂ : X → Bool,
          star (if o₁ = g0 v₁ ∧ o₂ = g1 v₁ then (1 : ℂ) else 0) *
          (if o₁ = g0 v₂ ∧ o₂ = g1 v₂ then 1 else 0) = if v₁ = v₂ then 1 else 0
      rw [Finset.sum_eq_single (g0 v₁)]
      · rw [Finset.sum_eq_single (g1 v₁)]
        · have hiff : (g0 v₁ = g0 v₂ ∧ g1 v₁ = g1 v₂) ↔ v₁ = v₂ := by
            constructor
            · rintro ⟨h0, h1⟩
              funext x'
              have h0' := congrFun h0 x'
              have h1' := congrFun h1 x'
              dsimp only [g0, g1] at h0' h1'
              cases hfx : f (x', y) <;> simp [hfx] at h0' h1' <;> assumption
            · rintro rfl; exact ⟨rfl, rfl⟩
          by_cases hv : v₁ = v₂
          · subst hv; simp
          · have hnot : ¬ (g0 v₁ = g0 v₂ ∧ g1 v₁ = g1 v₂) := fun h => hv (hiff.mp h)
            simp [hv, hnot]
        · intro o₂ _ ho₂; simp [ho₂]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro o₁ _ ho₁; simp [ho₁]
      · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma bool_xor_cancel (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

private lemma bool_xor_eq_of_eq_xor {a b c : Bool} (h : a = xor b c) : b = xor a c := by
  revert h; cases a <;> cases b <;> cases c <;> decide

private lemma bool_xor_solve {a b c d : Bool} (h : xor a b = xor c d) :
    d = xor c (xor a b) := by
  revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide

private lemma bool_xor_eq_of_eq_xor_xor {q₁ q₂ b₁ b₂ : Bool}
    (h : q₂ = xor (xor q₁ b₁) b₂) : xor q₁ b₁ = xor q₂ b₂ := by
  revert h; cases q₁ <;> cases q₂ <;> cases b₁ <;> cases b₂ <;> decide

private theorem sum_teleport_unique {X : Type} [Fintype X] [DecidableEq X]
    (x : X) (q₁ q₂ : Bool) (c : ℂ) (u₁ : X → Bool) :
    ∑ u₂ : X → Bool,
      (if Function.update u₁ x false = Function.update u₂ x false ∧
          xor q₁ (u₁ x) = xor q₂ (u₂ x) then c else 0) = c := by
  let u₂₀ : X → Bool := Function.update u₁ x (xor q₂ (xor q₁ (u₁ x)))
  rw [Finset.sum_eq_single u₂₀]
  · have h1 : Function.update u₁ x false = Function.update u₂₀ x false := by
      funext z; by_cases hz : z = x <;> simp [u₂₀, hz]
    have h2 : xor q₁ (u₁ x) = xor q₂ (u₂₀ x) := by
      simp only [u₂₀, Function.update_self]
      cases q₁ <;> cases q₂ <;> cases u₁ x <;> rfl
    simp [h1, h2]
  · intro u₂ _ hu₂
    have hnot : ¬(Function.update u₁ x false = Function.update u₂ x false ∧
        xor q₁ (u₁ x) = xor q₂ (u₂ x)) := by
      rintro ⟨hup, hxor⟩
      apply hu₂
      funext z
      by_cases hz : z = x
      · subst hz; simp only [u₂₀, Function.update_self]
        exact bool_xor_solve hxor
      · simp only [u₂₀, Function.update_of_ne hz]
        simpa [hz] using (congrFun hup z).symm
    simp [hnot]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem eval_teleport_alice_sum {X : Type} [Fintype X] [DecidableEq X]
    (x : X) (M : Matrix Bool Bool ℂ) (q₁ q₂ : Bool) (u₁ u₂ : X → Bool)
    (g0 g1 : (X → Bool) → X → Bool)
    (hg0_x : ∀ u : X → Bool, g0 u x = u x)
    (hup_implies_g1 : Function.update u₁ x false = Function.update u₂ x false → g1 u₁ = g1 u₂)
    (hup_implies_g0 : Function.update u₁ x false = Function.update u₂ x false →
      Function.update (g0 u₁) x false = Function.update (g0 u₂) x false) :
    (∑ a : Bool, ∑ b : Bool, ∑ uR : X → Bool, ∑ vR : X → Bool,
      ∑ a₂ : Bool, ∑ b₂ : Bool, ∑ r₂ : X → Bool, ∑ v₂ : X → Bool,
        (∑ a₁ : Bool, ∑ b₁ : Bool, ∑ r₁ : X → Bool, ∑ v₁ : X → Bool,
          (if a₁ = a ∧ b₁ = b ∧ r₁ = uR ∧ Function.update v₁ x false = vR ∧
              q₁ = xor a (v₁ x) then phaseBit b q₁ else 0) *
          ((if a₁ = a₂ ∧ b₁ = b₂ ∧ r₁ = Function.update u₁ x false ∧
              r₂ = Function.update u₂ x false then
            (2 : ℂ)⁻¹ * phaseBit b₁ (xor a₁ (u₁ x)) * phaseBit b₁ (xor a₁ (u₂ x)) *
              M (xor a₁ (u₁ x)) (xor a₁ (u₂ x)) else 0) *
          (if g1 u₁ = g1 u₂ ∧ v₁ = g0 u₁ ∧ v₂ = g0 u₂ then 1 else 0))) *
        star (if a₂ = a ∧ b₂ = b ∧ r₂ = uR ∧ Function.update v₂ x false = vR ∧
            q₂ = xor a (v₂ x) then phaseBit b q₂ else 0)) =
    if Function.update u₁ x false = Function.update u₂ x false ∧
        xor q₁ (u₁ x) = xor q₂ (u₂ x) then
      M q₁ q₂
    else 0 := by
  rw [Finset.sum_eq_single (xor q₁ (u₁ x))]
  · trans ∑ _b : Bool,
        (if Function.update u₁ x false = Function.update u₂ x false ∧
            xor q₁ (u₁ x) = xor q₂ (u₂ x) then (2 : ℂ)⁻¹ * M q₁ q₂ else 0)
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (Function.update u₁ x false)]
      · rw [Finset.sum_eq_single (Function.update (g0 u₁) x false)]
        · rw [Finset.sum_eq_single (xor q₁ (u₁ x))]
          · rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single (Function.update u₁ x false)]
              · rw [Finset.sum_eq_single (g0 u₂)]
                · rw [Finset.sum_eq_single (xor q₁ (u₁ x))]
                  · rw [Finset.sum_eq_single b]
                    · rw [Finset.sum_eq_single (Function.update u₁ x false)]
                      · rw [Finset.sum_eq_single (g0 u₁)]
                        · have hxq1 : xor (xor q₁ (u₁ x)) (u₁ x) = q₁ := bool_xor_cancel q₁ (u₁ x)
                          simp only [hg0_x, hxq1, true_and, and_true, ↓reduceIte]
                          by_cases hc : Function.update u₁ x false =
                              Function.update u₂ x false ∧ xor q₁ (u₁ x) = xor q₂ (u₂ x)
                          · rcases hc with ⟨hup, hxor⟩
                            simp only [hup, hxor, hup_implies_g1 hup, hup_implies_g0 hup,
                              bool_xor_cancel, ↓reduceIte, and_self, mul_one, star_phaseBit]
                            calc
                              phaseBit b q₁ *
                                  ((2 : ℂ)⁻¹ * phaseBit b q₁ * phaseBit b q₂ * M q₁ q₂) *
                                  phaseBit b q₂
                                  = (2 : ℂ)⁻¹ * (phaseBit b q₁ * phaseBit b q₁) *
                                      (phaseBit b q₂ * phaseBit b q₂) * M q₁ q₂ := by ring
                              _ = (2 : ℂ)⁻¹ * M q₁ q₂ := by
                                    rw [phaseBit_mul_self, phaseBit_mul_self]; ring
                          · simp only [hc, ↓reduceIte]
                            split_ifs with h1 h2 h3
                            · exfalso; exact hc ⟨h1, bool_xor_eq_of_eq_xor_xor h3.2⟩
                            · simp
                            · simp
                            · simp
                            · simp
                            · simp
                            · simp
                            · simp
                        · intro v₁ _ hv₁; simp [hv₁]
                        · intro hm; exact (hm (Finset.mem_univ _)).elim
                      · intro r₁ _ hr₁; simp [hr₁]
                      · intro hm; exact (hm (Finset.mem_univ _)).elim
                    · intro b₁ _ hb₁; simp [hb₁]
                    · intro hm; exact (hm (Finset.mem_univ _)).elim
                  · intro a₁ _ ha₁; simp [ha₁]
                  · intro hm; exact (hm (Finset.mem_univ _)).elim
                · intro v₂ _ hv₂; simp [hv₂]
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              · intro r₂ _ hr₂; simp [hr₂]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro b₂ _ hb₂; simp [hb₂]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro a₂ _ ha₂; simp [ha₂]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro vR _ hvR
          refine Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun b₂ _ =>
            Finset.sum_eq_zero fun r₂ _ => Finset.sum_eq_zero fun v₂ _ => ?_
          have hzero : (∑ a₁, ∑ b₁, ∑ r₁, ∑ v₁,
              (if a₁ = xor q₁ (u₁ x) ∧ b₁ = b ∧ r₁ = Function.update u₁ x false ∧
                  Function.update v₁ x false = vR ∧ q₁ = xor (xor q₁ (u₁ x)) (v₁ x)
                then phaseBit b q₁ else 0) *
              ((if a₁ = a₂ ∧ b₁ = b₂ ∧ r₁ = Function.update u₁ x false ∧
                  r₂ = Function.update u₂ x false
                then (2 : ℂ)⁻¹ * phaseBit b₁ (xor a₁ (u₁ x)) *
                  phaseBit b₁ (xor a₁ (u₂ x)) * M (xor a₁ (u₁ x)) (xor a₁ (u₂ x))
                else 0) *
              (if g1 u₁ = g1 u₂ ∧ v₁ = g0 u₁ ∧ v₂ = g0 u₂ then 1 else 0))) = 0 := by
            refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun b₁ _ =>
              Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun v₁ _ => ?_
            by_cases hv : v₁ = g0 u₁
            · subst hv; simp [Ne.symm hvR]
            · simp [hv]
          rw [hzero, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro uR _ huR
        refine Finset.sum_eq_zero fun vR _ => Finset.sum_eq_zero fun a₂ _ =>
          Finset.sum_eq_zero fun b₂ _ => Finset.sum_eq_zero fun r₂ _ =>
          Finset.sum_eq_zero fun v₂ _ => ?_
        have hzero : (∑ a₁, ∑ b₁, ∑ r₁, ∑ v₁,
            (if a₁ = xor q₁ (u₁ x) ∧ b₁ = b ∧ r₁ = uR ∧
                Function.update v₁ x false = vR ∧ q₁ = xor (xor q₁ (u₁ x)) (v₁ x)
              then phaseBit b q₁ else 0) *
            ((if a₁ = a₂ ∧ b₁ = b₂ ∧ r₁ = Function.update u₁ x false ∧
                r₂ = Function.update u₂ x false
              then (2 : ℂ)⁻¹ * phaseBit b₁ (xor a₁ (u₁ x)) *
                phaseBit b₁ (xor a₁ (u₂ x)) * M (xor a₁ (u₁ x)) (xor a₁ (u₂ x))
              else 0) *
            (if g1 u₁ = g1 u₂ ∧ v₁ = g0 u₁ ∧ v₂ = g0 u₂ then 1 else 0))) = 0 := by
          refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun b₁ _ =>
            Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun v₁ _ => ?_
          by_cases hr : r₁ = uR
          · subst hr; simp [huR]
          · simp [hr]
        rw [hzero, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · by_cases hc : Function.update u₁ x false = Function.update u₂ x false ∧
          xor q₁ (u₁ x) = xor q₂ (u₂ x)
      · simp [hc]
      · simp [hc]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun uR _ =>
      Finset.sum_eq_zero fun vR _ => Finset.sum_eq_zero fun a₂ _ =>
      Finset.sum_eq_zero fun b₂ _ => Finset.sum_eq_zero fun r₂ _ =>
      Finset.sum_eq_zero fun v₂ _ => ?_
    have hzero : (∑ a₁, ∑ b₁, ∑ r₁, ∑ v₁,
        (if a₁ = a ∧ b₁ = b ∧ r₁ = uR ∧ Function.update v₁ x false = vR ∧
            q₁ = xor a (v₁ x) then phaseBit b q₁ else 0) *
        ((if a₁ = a₂ ∧ b₁ = b₂ ∧ r₁ = Function.update u₁ x false ∧
            r₂ = Function.update u₂ x false
          then (2 : ℂ)⁻¹ * phaseBit b₁ (xor a₁ (u₁ x)) *
            phaseBit b₁ (xor a₁ (u₂ x)) * M (xor a₁ (u₁ x)) (xor a₁ (u₂ x))
          else 0) *
        (if g1 u₁ = g1 u₂ ∧ v₁ = g0 u₁ ∧ v₂ = g0 u₂ then 1 else 0))) = 0 := by
      refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun b₁ _ =>
        Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun v₁ _ => ?_
      by_cases hv : v₁ = g0 u₁
      · subst hv
        have hne : q₁ ≠ xor a (g0 u₁ x) := fun h => by
          rw [hg0_x] at h; exact ha (bool_xor_eq_of_eq_xor h)
        simp [hne]
      · simp [hv]
    rw [hzero, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem eval_teleport_bob_sum {X : Type} [Fintype X] [DecidableEq X]
    (x : X) (M : Matrix Bool Bool ℂ) (q₁ q₂ : Bool) (u₁ u₂ : X → Bool)
    (g0 g1 : (X → Bool) → X → Bool)
    (hg1_x : ∀ u : X → Bool, g1 u x = u x)
    (hup_implies_g0 : Function.update u₁ x false = Function.update u₂ x false → g0 u₁ = g0 u₂)
    (hup_implies_g1 : Function.update u₁ x false = Function.update u₂ x false →
      Function.update (g1 u₁) x false = Function.update (g1 u₂) x false) :
    (∑ a : Bool, ∑ b : Bool, ∑ vR : X → Bool,
      ∑ a₂ : Bool, ∑ b₂ : Bool, ∑ v₂ : X → Bool,
        (∑ a₁ : Bool, ∑ b₁ : Bool, ∑ v₁ : X → Bool,
          (if a₁ = a ∧ b₁ = b ∧ Function.update v₁ x false = vR ∧
              q₁ = xor a (v₁ x) then phaseBit b q₁ else 0) *
          ((if a₁ = a₂ ∧ b₁ = b₂ ∧
              Function.update u₁ x false = Function.update u₂ x false then
            (2 : ℂ)⁻¹ * phaseBit b₁ (xor a₁ (u₁ x)) * phaseBit b₁ (xor a₁ (u₂ x)) *
              M (xor a₁ (u₁ x)) (xor a₁ (u₂ x)) else 0) *
          (if g0 u₁ = g0 u₂ ∧ v₁ = g1 u₁ ∧ v₂ = g1 u₂ then 1 else 0))) *
        star (if a₂ = a ∧ b₂ = b ∧ Function.update v₂ x false = vR ∧
            q₂ = xor a (v₂ x) then phaseBit b q₂ else 0)) =
    if Function.update u₁ x false = Function.update u₂ x false ∧
        xor q₁ (u₁ x) = xor q₂ (u₂ x) then
      M q₁ q₂
    else 0 := by
  rw [Finset.sum_eq_single (xor q₁ (u₁ x))]
  · trans ∑ _b : Bool,
        (if Function.update u₁ x false = Function.update u₂ x false ∧
            xor q₁ (u₁ x) = xor q₂ (u₂ x) then (2 : ℂ)⁻¹ * M q₁ q₂ else 0)
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (Function.update (g1 u₁) x false)]
      · rw [Finset.sum_eq_single (xor q₁ (u₁ x))]
        · rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single (g1 u₂)]
            · rw [Finset.sum_eq_single (xor q₁ (u₁ x))]
              · rw [Finset.sum_eq_single b]
                · rw [Finset.sum_eq_single (g1 u₁)]
                  · have hxq1 : xor (xor q₁ (u₁ x)) (u₁ x) = q₁ := bool_xor_cancel q₁ (u₁ x)
                    simp only [hg1_x, hxq1, true_and, and_true, ↓reduceIte]
                    by_cases hc : Function.update u₁ x false = Function.update u₂ x false ∧
                        xor q₁ (u₁ x) = xor q₂ (u₂ x)
                    · rcases hc with ⟨hup, hxor⟩
                      simp only [hup, hxor, hup_implies_g0 hup, hup_implies_g1 hup,
                        bool_xor_cancel, ↓reduceIte, and_self, mul_one, star_phaseBit]
                      calc
                        phaseBit b q₁ *
                            ((2 : ℂ)⁻¹ * phaseBit b q₁ * phaseBit b q₂ * M q₁ q₂) *
                            phaseBit b q₂
                            = (2 : ℂ)⁻¹ * (phaseBit b q₁ * phaseBit b q₁) *
                                (phaseBit b q₂ * phaseBit b q₂) * M q₁ q₂ := by ring
                        _ = (2 : ℂ)⁻¹ * M q₁ q₂ := by
                              rw [phaseBit_mul_self, phaseBit_mul_self]; ring
                    · simp only [hc, ↓reduceIte]
                      split_ifs with h1 h2 h3
                      · exfalso; exact hc ⟨h1, bool_xor_eq_of_eq_xor_xor h3.2⟩
                      · simp
                      · simp
                      · simp
                      · simp
                      · simp
                      · simp
                      · simp
                  · intro v₁ _ hv₁; simp [hv₁]
                  · intro hm; exact (hm (Finset.mem_univ _)).elim
                · intro b₁ _ hb₁; simp [hb₁]
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              · intro a₁ _ ha₁; simp [ha₁]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro v₂ _ hv₂; simp [hv₂]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro b₂ _ hb₂; simp [hb₂]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro a₂ _ ha₂; simp [ha₂]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro vR _ hvR
        refine Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun b₂ _ =>
          Finset.sum_eq_zero fun v₂ _ => ?_
        have hzero : (∑ a₁, ∑ b₁, ∑ v₁,
            (if a₁ = xor q₁ (u₁ x) ∧ b₁ = b ∧ Function.update v₁ x false = vR ∧
                q₁ = xor (xor q₁ (u₁ x)) (v₁ x) then phaseBit b q₁ else 0) *
            ((if a₁ = a₂ ∧ b₁ = b₂ ∧
                Function.update u₁ x false = Function.update u₂ x false
              then (2 : ℂ)⁻¹ * phaseBit b₁ (xor a₁ (u₁ x)) *
                phaseBit b₁ (xor a₁ (u₂ x)) * M (xor a₁ (u₁ x)) (xor a₁ (u₂ x))
              else 0) *
            (if g0 u₁ = g0 u₂ ∧ v₁ = g1 u₁ ∧ v₂ = g1 u₂ then 1 else 0))) = 0 := by
          refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun b₁ _ =>
            Finset.sum_eq_zero fun v₁ _ => ?_
          by_cases hv : v₁ = g1 u₁
          · subst hv; simp [Ne.symm hvR]
          · simp [hv]
        rw [hzero, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · by_cases hc : Function.update u₁ x false = Function.update u₂ x false ∧
          xor q₁ (u₁ x) = xor q₂ (u₂ x)
      · simp [hc]
      · simp [hc]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun vR _ =>
      Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun b₂ _ =>
      Finset.sum_eq_zero fun v₂ _ => ?_
    have hzero : (∑ a₁, ∑ b₁, ∑ v₁,
        (if a₁ = a ∧ b₁ = b ∧ Function.update v₁ x false = vR ∧
            q₁ = xor a (v₁ x) then phaseBit b q₁ else 0) *
        ((if a₁ = a₂ ∧ b₁ = b₂ ∧
            Function.update u₁ x false = Function.update u₂ x false
          then (2 : ℂ)⁻¹ * phaseBit b₁ (xor a₁ (u₁ x)) *
            phaseBit b₁ (xor a₁ (u₂ x)) * M (xor a₁ (u₁ x)) (xor a₁ (u₂ x))
          else 0) *
        (if g0 u₁ = g0 u₂ ∧ v₁ = g1 u₁ ∧ v₂ = g1 u₂ then 1 else 0))) = 0 := by
      refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun b₁ _ =>
        Finset.sum_eq_zero fun v₁ _ => ?_
      by_cases hv : v₁ = g1 u₁
      · subst hv
        have hne : q₁ ≠ xor a (g1 u₁ x) := fun h => by
          rw [hg1_x] at h; exact ha (bool_xor_eq_of_eq_xor h)
        simp [hne]
      · simp [hv]
    rw [hzero, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem isFRoutingDiamondCorrect_teleport_alice {X Y : Type} [Fintype X] [DecidableEq X]
    (f : X × Y → Bool) (x : X) (y : Y) (hxy : f (x, y) = false) :
    ∃ D : QuantumChannel (teleportFRoutingProtocol f).M Bool,
      diamondNormDiff (D.comp ((teleportFRoutingProtocol f).firstRoundChannelAlice x y))
        (QuantumChannel.id Bool) ≤ 0 := by
  have hinv_two : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    have h1 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    rw [← Complex.ofReal_mul, h1]; push_cast; rfl
  have hdec : ∀ {B : Type} [Fintype B] [DecidableEq B]
      (Φ : QuantumChannel Bool B) (D : QuantumChannel B Bool),
      (∀ M : Matrix Bool Bool ℂ, D.apply (Φ.apply M) = M) →
      diamondNormDiff (D.comp Φ) (QuantumChannel.id Bool) ≤ 0 := by
    intro B _ _ Φ D hEq
    have hEq' : ∀ M : Matrix Bool Bool ℂ, (D.comp Φ).apply M = (QuantumChannel.id Bool).apply M :=
      fun M => (apply_comp D Φ M).trans ((hEq M).trans (apply_id M).symm)
    rw [diamondNormDiff_congr_left hEq', diamondNormDiff_self]
  have hcard_ne : (Fintype.card (X → Bool) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := X → Bool)).ne'
  -- Alice's decoder when `f (x, y) = false`: apply `Z^b X^a` to qubit `v₀ x`, trace out the rest.
  let idxE := Fintype.equivFin (Bool × Bool × (X → Bool) × (X → Bool))
  let D : QuantumChannel ((Bool × Bool × (X → Bool)) × (X → Bool)) Bool :=
    { numKraus := Fintype.card (Bool × Bool × (X → Bool) × (X → Bool))
      kraus := fun k =>
        let t := idxE.symm k
        Matrix.of fun q m =>
          if m.1.1 = t.1 ∧ m.1.2.1 = t.2.1 ∧ m.1.2.2 = t.2.2.1 ∧
              Function.update m.2 x false = t.2.2.2 ∧ q = xor t.1 (m.2 x) then
            phaseBit t.2.1 q
          else 0
      tracePreserving := by
        ext ⟨⟨a₁, b₁, u₁⟩, v₁⟩ ⟨⟨a₂, b₂, u₂⟩, v₂⟩
        rw [Matrix.sum_apply, ← idxE.sum_comp]
        simp only [Equiv.symm_apply_apply, Matrix.mul_apply, conjTranspose_apply, of_apply,
          Matrix.one_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single b₁]
          · rw [Finset.sum_eq_single u₁]
            · rw [Finset.sum_eq_single (Function.update v₁ x false)]
              · rw [Finset.sum_eq_single (xor a₁ (v₁ x))]
                · simp only [true_and, ↓reduceIte]
                  by_cases heq : a₁ = a₂ ∧ b₁ = b₂ ∧ u₁ = u₂ ∧ v₁ = v₂
                  · rcases heq with ⟨rfl, rfl, rfl, rfl⟩
                    simp [star_phaseBit, phaseBit_mul_self]
                  · have hne : ((a₁, b₁, u₁), v₁) ≠ ((a₂, b₂, u₂), v₂) := fun h => by
                      rcases Prod.mk.inj h with ⟨h1, rfl⟩
                      rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
                      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
                      exact heq ⟨rfl, rfl, rfl, rfl⟩
                    have hnot : ¬(a₂ = a₁ ∧ b₂ = b₁ ∧ u₂ = u₁ ∧
                        Function.update v₂ x false = Function.update v₁ x false ∧
                        v₁ x = v₂ x) := by
                      rintro ⟨rfl, rfl, rfl, hup, hvx⟩
                      apply heq
                      refine ⟨rfl, rfl, rfl, ?_⟩
                      funext z
                      by_cases hz : z = x
                      · subst hz; exact hvx
                      · simpa [hz] using (congrFun hup z).symm
                    simp only [hne, ↓reduceIte]
                    split_ifs with hc
                    · exfalso
                      have hvx : v₁ x = v₂ x := by
                        have hx := hc.2.2.2.2
                        revert hx
                        cases a₁ <;> cases v₁ x <;> cases v₂ x <;> decide
                      exact hnot ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hvx⟩
                    · simp
                · intro q _ hq; simp [hq]
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              · intro v _ hv; simp [Ne.symm hv]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro u _ hu; simp [Ne.symm hu]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro b _ hb; simp [Ne.symm hb]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro a _ ha; simp [Ne.symm ha]
        · intro hm; exact (hm (Finset.mem_univ _)).elim }
  let D' : QuantumChannel (teleportFRoutingProtocol f).M Bool := D
  refine ⟨D', hdec _ D' fun M => ?_⟩
  rw [apply_firstRoundChannelAlice_of_decomp (teleportFRoutingProtocol f) x y _ _ _
      (pureState_maxEntangled_decomp (X → Bool)),
    map_sum]
  ext q₁ q₂
  rw [Matrix.sum_apply]
  have hterm : ∀ p : (X → Bool) × (X → Bool),
      (D.apply ((Fintype.card (X → Bool) : ℂ)⁻¹ •
        (((teleportFRoutingProtocol f).aliceToAlice x).apply (M ⊗ₖ single p.1 p.2 1) ⊗ₖ
          ((teleportFRoutingProtocol f).bobToAlice y).apply (single p.1 p.2 1)))) q₁ q₂ =
      if Function.update p.1 x false = Function.update p.2 x false ∧
          xor q₁ (p.1 x) = xor q₂ (p.2 x) then
        (Fintype.card (X → Bool) : ℂ)⁻¹ * M q₁ q₂
      else 0 := by
    intro ⟨u₁, u₂⟩
    let A_mat : Matrix (Bool × Bool × (X → Bool)) (Bool × Bool × (X → Bool)) ℂ :=
      ((teleportFRoutingProtocol f).aliceToAlice x).apply (M ⊗ₖ single u₁ u₂ (1 : ℂ))
    let B_mat : Matrix (X → Bool) (X → Bool) ℂ :=
      ((teleportFRoutingProtocol f).bobToAlice y).apply (single u₁ u₂ (1 : ℂ))
    change (D.apply ((Fintype.card (X → Bool) : ℂ)⁻¹ • (A_mat ⊗ₖ B_mat))) q₁ q₂ = _
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, apply_eq, Matrix.sum_apply, ← idxE.sum_comp]
    have hA : ∀ (a₁ b₁ a₂ b₂ : Bool) (r₁ r₂ : X → Bool),
        A_mat (a₁, b₁, r₁) (a₂, b₂, r₂) =
        if a₁ = a₂ ∧ b₁ = b₂ ∧ r₁ = Function.update u₁ x false ∧
            r₂ = Function.update u₂ x false then
          (2 : ℂ)⁻¹ * phaseBit b₁ (xor a₁ (u₁ x)) * phaseBit b₁ (xor a₁ (u₂ x)) *
            M (xor a₁ (u₁ x)) (xor a₁ (u₂ x))
        else 0 := by
      intro a₁ b₁ a₂ b₂ r₁ r₂
      dsimp only [A_mat]
      rw [NLQCProtocol.apply_aliceToAlice]
      let V : Matrix ((Bool × Bool × (X → Bool)) × (Bool × Bool)) (Bool × (X → Bool)) ℂ :=
        Matrix.of fun out inp =>
          if out.1.1 = xor inp.1 (inp.2 x) ∧ out.2.1 = xor inp.1 (inp.2 x) ∧
              out.1.2.1 = out.2.2 ∧ out.1.2.2 = Function.update inp.2 x false then
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * phaseBit out.2.2 inp.1
          else 0
      have hV : ((teleportFRoutingProtocol f).alice x).apply (M ⊗ₖ single u₁ u₂ (1 : ℂ)) =
          V * (M ⊗ₖ single u₁ u₂ (1 : ℂ)) * Vᴴ := by
        change (ofIsometry V _).apply _ = _
        exact apply_ofIsometry V _ _
      change Cslib.Quantum.partialTraceRight
          (((teleportFRoutingProtocol f).alice x).apply (M ⊗ₖ single u₁ u₂ (1 : ℂ)))
          (a₁, b₁, r₁) (a₂, b₂, r₂) = _
      rw [hV]
      change Cslib.Quantum.partialTraceRight (V * (M ⊗ₖ single u₁ u₂ (1 : ℂ)) * Vᴴ)
          (a₁, b₁, r₁) (a₂, b₂, r₂) = _
      rw [Cslib.Quantum.partialTraceRight_apply]
      simp only [Matrix.mul_apply, conjTranspose_apply, V, of_apply, kroneckerMap_apply,
        single_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single b₁]
        · rw [Finset.sum_eq_single (xor a₁ (u₂ x))]
          · rw [Finset.sum_eq_single u₂]
            · rw [Finset.sum_eq_single (xor a₁ (u₁ x))]
              · rw [Finset.sum_eq_single u₁]
                · have hx1 : xor (xor a₁ (u₁ x)) (u₁ x) = a₁ := by
                    cases a₁ <;> cases u₁ x <;> rfl
                  have hx2 : xor (xor a₁ (u₂ x)) (u₂ x) = a₁ := by
                    cases a₁ <;> cases u₂ x <;> rfl
                  simp only [hx1, hx2, ↓reduceIte, true_and, and_true, mul_one]
                  by_cases hc : a₁ = a₂ ∧ b₁ = b₂ ∧
                      r₁ = Function.update u₁ x false ∧ r₂ = Function.update u₂ x false
                  · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
                    simp only [↓reduceIte, and_self, star_mul', RCLike.star_def,
                      Complex.conj_ofReal, star_phaseBit]
                    calc
                      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * phaseBit b₁ (xor a₁ (u₁ x)) *
                          M (xor a₁ (u₁ x)) (xor a₁ (u₂ x)) *
                          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * phaseBit b₁ (xor a₁ (u₂ x)))
                          = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                              phaseBit b₁ (xor a₁ (u₁ x)) * phaseBit b₁ (xor a₁ (u₂ x)) *
                              M (xor a₁ (u₁ x)) (xor a₁ (u₂ x)) := by ring
                      _ = _ := by rw [hinv_two]
                  · simp only [hc, ↓reduceIte]
                    split_ifs with h1 h2
                    · exfalso; exact hc ⟨h2.1.symm, h2.2.1.symm, h1, h2.2.2⟩
                    · simp
                    · simp
                    · simp
                · intro u _ hu; simp [Ne.symm hu]
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              · intro q _ hq
                have hne : a₁ ≠ xor q (u₁ x) := fun h => hq (by
                  revert h; cases a₁ <;> cases q <;> cases u₁ x <;> decide)
                refine Finset.sum_eq_zero fun v _ => ?_
                by_cases hv : v = u₁
                · subst hv; simp [hne]
                · simp [Ne.symm hv]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro u _ hu; simp [Ne.symm hu]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro q _ hq
            have hne : a₁ ≠ xor q (u₂ x) := fun h => hq (by
              revert h; cases a₁ <;> cases q <;> cases u₂ x <;> decide)
            refine Finset.sum_eq_zero fun v _ => ?_
            by_cases hv : v = u₂
            · subst hv; simp [hne]
            · rw [Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun v' _ => by
                simp [Ne.symm hv], zero_mul]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro b _ hb
          refine Finset.sum_eq_zero fun q₂ _ => Finset.sum_eq_zero fun v₂ _ => ?_
          rw [Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun v₁ _ => by
            simp [Ne.symm hb], zero_mul]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun q₂ _ =>
          Finset.sum_eq_zero fun v₂ _ => ?_
        rw [Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun v₁ _ => by
          by_cases h1 : a₁ = xor q₁ (v₁ x)
          · have h2 : a ≠ xor q₁ (v₁ x) := fun h => ha (h.trans h1.symm)
            simp [h1, h2]
          · simp [h1], zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    -- Compute Bob's reduced output `(P.bobToAlice y).apply (single u₁ u₂ 1)` entrywise:
    let g0 (u : X → Bool) : X → Bool := fun x' => if f (x', y) then false else u x'
    let g1 (u : X → Bool) : X → Bool := fun x' => if f (x', y) then u x' else false
    have hB : ∀ (v₁ v₂ : X → Bool),
        B_mat v₁ v₂ =
        if g1 u₁ = g1 u₂ ∧ v₁ = g0 u₁ ∧ v₂ = g0 u₂ then 1 else 0 := by
      intro v₁ v₂
      dsimp only [B_mat]
      rw [NLQCProtocol.apply_bobToAlice]
      let W : Matrix ((X → Bool) × (X → Bool)) (X → Bool) ℂ :=
        Matrix.of fun out v =>
          if out.1 = (fun x' => if f (x', y) then false else v x') ∧
              out.2 = (fun x' => if f (x', y) then v x' else false) then 1 else 0
      have hW : ((teleportFRoutingProtocol f).bob y).apply (single u₁ u₂ (1 : ℂ)) =
          W * single u₁ u₂ (1 : ℂ) * Wᴴ := by
        change (ofIsometry W _).apply _ = _
        exact apply_ofIsometry W _ _
      change Cslib.Quantum.partialTraceRight
          (((teleportFRoutingProtocol f).bob y).apply (single u₁ u₂ (1 : ℂ))) v₁ v₂ = _
      rw [hW]
      change Cslib.Quantum.partialTraceRight (W * single u₁ u₂ (1 : ℂ) * Wᴴ) v₁ v₂ = _
      rw [Cslib.Quantum.partialTraceRight_apply]
      simp only [Matrix.mul_apply, conjTranspose_apply, W, of_apply, single_apply]
      rw [Finset.sum_eq_single (g1 u₁)]
      · rw [Finset.sum_eq_single u₂]
        · rw [Finset.sum_eq_single u₁]
          · dsimp only [g0, g1]
            simp only [↓reduceIte, and_self, mul_one]
            by_cases hc : (fun x' => if f (x', y) = true then u₁ x' else false) =
                  (fun x' => if f (x', y) = true then u₂ x' else false) ∧
                v₁ = (fun x' => if f (x', y) = true then false else u₁ x') ∧
                v₂ = (fun x' => if f (x', y) = true then false else u₂ x')
            · rcases hc with ⟨hg1, rfl, rfl⟩; simp
            · simp only [hc, ↓reduceIte]
              split_ifs with h1 h2
              · exfalso; exact hc ⟨h2.2, h1.1, h2.1⟩
              · simp
              · simp
              · simp
          · intro u _ hu; simp [Ne.symm hu]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro u _ hu; simp [Ne.symm hu]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro w _ hw
        refine Finset.sum_eq_zero fun v₂' _ => ?_
        rw [Finset.sum_eq_zero fun v₁' _ => by
          by_cases hv : v₁' = u₁
          · subst hv
            have hne : ¬ (v₁ = (fun x' => if f (x', y) = true then false else v₁' x') ∧
                w = (fun x' => if f (x', y) = true then v₁' x' else false)) := fun h => hw h.2
            simp only [hne, ↓reduceIte, zero_mul]
          · simp [Ne.symm hv], zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    -- Now evaluate `∑ t, (K_t * (A ⊗ B) * K_tᴴ) q₁ q₂`:
    change (Fintype.card (X → Bool) : ℂ)⁻¹ *
        ∑ t : Bool × Bool × (X → Bool) × (X → Bool),
          (D.kraus (idxE t) * (A_mat ⊗ₖ B_mat) * (D.kraus (idxE t))ᴴ) q₁ q₂ = _
    have hK : ∀ t : Bool × Bool × (X → Bool) × (X → Bool),
        D.kraus (idxE t) = Matrix.of fun q m =>
          if m.1.1 = t.1 ∧ m.1.2.1 = t.2.1 ∧ m.1.2.2 = t.2.2.1 ∧
              Function.update m.2 x false = t.2.2.2 ∧ q = xor t.1 (m.2 x) then
            phaseBit t.2.1 q
          else 0 := fun t => by simp [D]
    have hMul : ∀ (a b : Bool) (uR vR : X → Bool),
        (D.kraus (idxE (a, b, uR, vR)) * (A_mat ⊗ₖ B_mat) *
          (D.kraus (idxE (a, b, uR, vR)))ᴴ) q₁ q₂ =
        ∑ a₂ : Bool, ∑ b₂ : Bool, ∑ r₂ : X → Bool, ∑ v₂ : X → Bool,
          (∑ a₁ : Bool, ∑ b₁ : Bool, ∑ r₁ : X → Bool, ∑ v₁ : X → Bool,
            (if a₁ = a ∧ b₁ = b ∧ r₁ = uR ∧ Function.update v₁ x false = vR ∧
                q₁ = xor a (v₁ x) then phaseBit b q₁ else 0) *
            ((if a₁ = a₂ ∧ b₁ = b₂ ∧ r₁ = Function.update u₁ x false ∧
                r₂ = Function.update u₂ x false then
              (2 : ℂ)⁻¹ * phaseBit b₁ (xor a₁ (u₁ x)) * phaseBit b₁ (xor a₁ (u₂ x)) *
                M (xor a₁ (u₁ x)) (xor a₁ (u₂ x)) else 0) *
            (if g1 u₁ = g1 u₂ ∧ v₁ = g0 u₁ ∧ v₂ = g0 u₂ then 1 else 0))) *
          star (if a₂ = a ∧ b₂ = b ∧ r₂ = uR ∧ Function.update v₂ x false = vR ∧
              q₂ = xor a (v₂ x) then phaseBit b q₂ else 0) := fun a b uR vR => by
      rw [hK (a, b, uR, vR), Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, kroneckerMap_apply,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ =>
        Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun v₂ _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun v₁ _ => ?_
      rw [hA a₁ b₁ a₂ b₂ r₁ r₂, hB v₁ v₂]
    have hsum :
        ∑ t : Bool × Bool × (X → Bool) × (X → Bool),
          (D.kraus (idxE t) * (A_mat ⊗ₖ B_mat) * (D.kraus (idxE t))ᴴ) q₁ q₂ =
        ∑ a : Bool, ∑ b : Bool, ∑ uR : X → Bool, ∑ vR : X → Bool,
          ∑ a₂ : Bool, ∑ b₂ : Bool, ∑ r₂ : X → Bool, ∑ v₂ : X → Bool,
            (∑ a₁ : Bool, ∑ b₁ : Bool, ∑ r₁ : X → Bool, ∑ v₁ : X → Bool,
              (if a₁ = a ∧ b₁ = b ∧ r₁ = uR ∧ Function.update v₁ x false = vR ∧
                  q₁ = xor a (v₁ x) then phaseBit b q₁ else 0) *
              ((if a₁ = a₂ ∧ b₁ = b₂ ∧ r₁ = Function.update u₁ x false ∧
                  r₂ = Function.update u₂ x false then
                (2 : ℂ)⁻¹ * phaseBit b₁ (xor a₁ (u₁ x)) * phaseBit b₁ (xor a₁ (u₂ x)) *
                  M (xor a₁ (u₁ x)) (xor a₁ (u₂ x)) else 0) *
              (if g1 u₁ = g1 u₂ ∧ v₁ = g0 u₁ ∧ v₂ = g0 u₂ then 1 else 0))) *
            star (if a₂ = a ∧ b₂ = b ∧ r₂ = uR ∧ Function.update v₂ x false = vR ∧
                q₂ = xor a (v₂ x) then phaseBit b q₂ else 0) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun uR _ => Finset.sum_congr rfl fun vR _ => hMul a b uR vR
    have hg0_x : ∀ u : X → Bool, g0 u x = u x := fun u => by simp [g0, hxy]
    have hup_implies_g1 : Function.update u₁ x false = Function.update u₂ x false →
        g1 u₁ = g1 u₂ := by
      intro hup; funext z
      by_cases hz : z = x
      · subst hz; simp [g1, hxy]
      · have hEq : u₁ z = u₂ z := by simpa [hz] using congrFun hup z
        simp [g1, hEq]
    have hup_implies_g0 : Function.update u₁ x false = Function.update u₂ x false →
        Function.update (g0 u₁) x false = Function.update (g0 u₂) x false := by
      intro hup; funext z
      by_cases hz : z = x
      · subst hz; simp
      · have hEq : u₁ z = u₂ z := by simpa [hz] using congrFun hup z
        simp [hz, g0, hEq]
    rw [hsum, eval_teleport_alice_sum x M q₁ q₂ u₁ u₂ g0 g1 hg0_x hup_implies_g1 hup_implies_g0]
    split_ifs <;> simp
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun u₁ _ =>
    Finset.sum_congr rfl fun u₂ _ => hterm (u₁, u₂)).trans ?_
  simp_rw [sum_teleport_unique, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  rw [mul_inv_cancel₀ hcard_ne, one_mul]

private theorem isFRoutingDiamondCorrect_teleport_bob {X Y : Type} [Fintype X] [DecidableEq X]
    (f : X × Y → Bool) (x : X) (y : Y) (hxy : f (x, y) = true) :
    ∃ D : QuantumChannel (teleportFRoutingProtocol f).M' Bool,
      diamondNormDiff (D.comp ((teleportFRoutingProtocol f).firstRoundChannelBob x y))
        (QuantumChannel.id Bool) ≤ 0 := by
  have hinv_two : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    have h1 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    rw [← Complex.ofReal_mul, h1]; push_cast; rfl
  have hdec : ∀ {B : Type} [Fintype B] [DecidableEq B]
      (Φ : QuantumChannel Bool B) (D : QuantumChannel B Bool),
      (∀ M : Matrix Bool Bool ℂ, D.apply (Φ.apply M) = M) →
      diamondNormDiff (D.comp Φ) (QuantumChannel.id Bool) ≤ 0 := by
    intro B _ _ Φ D hEq
    have hEq' : ∀ M : Matrix Bool Bool ℂ, (D.comp Φ).apply M = (QuantumChannel.id Bool).apply M :=
      fun M => (apply_comp D Φ M).trans ((hEq M).trans (apply_id M).symm)
    rw [diamondNormDiff_congr_left hEq', diamondNormDiff_self]
  have hcard_ne : (Fintype.card (X → Bool) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := X → Bool)).ne'
  -- Bob's decoder when `f (x, y) = true`: apply `Z^b X^a` to qubit `v₁ x`, trace out the rest.
  let idxE := Fintype.equivFin (Bool × Bool × (X → Bool))
  let D : QuantumChannel ((Bool × Bool) × (X → Bool)) Bool :=
    { numKraus := Fintype.card (Bool × Bool × (X → Bool))
      kraus := fun k =>
        let t := idxE.symm k
        Matrix.of fun q m' =>
          if m'.1.1 = t.1 ∧ m'.1.2 = t.2.1 ∧
              Function.update m'.2 x false = t.2.2 ∧ q = xor t.1 (m'.2 x) then
            phaseBit t.2.1 q
          else 0
      tracePreserving := by
        ext ⟨⟨a₁, b₁⟩, v₁⟩ ⟨⟨a₂, b₂⟩, v₂⟩
        rw [Matrix.sum_apply, ← idxE.sum_comp]
        simp only [Equiv.symm_apply_apply, Matrix.mul_apply, conjTranspose_apply, of_apply,
          Matrix.one_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single b₁]
          · rw [Finset.sum_eq_single (Function.update v₁ x false)]
            · rw [Finset.sum_eq_single (xor a₁ (v₁ x))]
              · simp only [true_and, ↓reduceIte]
                by_cases heq : a₁ = a₂ ∧ b₁ = b₂ ∧ v₁ = v₂
                · rcases heq with ⟨rfl, rfl, rfl⟩
                  simp [star_phaseBit, phaseBit_mul_self]
                · have hne : ((a₁, b₁), v₁) ≠ ((a₂, b₂), v₂) := fun h => by
                    rcases Prod.mk.inj h with ⟨h1, rfl⟩
                    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
                    exact heq ⟨rfl, rfl, rfl⟩
                  have hnot : ¬(a₂ = a₁ ∧ b₂ = b₁ ∧
                      Function.update v₂ x false = Function.update v₁ x false ∧
                      v₁ x = v₂ x) := by
                    rintro ⟨rfl, rfl, hup, hvx⟩
                    apply heq
                    refine ⟨rfl, rfl, ?_⟩
                    funext z
                    by_cases hz : z = x
                    · subst hz; exact hvx
                    · simpa [hz] using (congrFun hup z).symm
                  simp only [hne, ↓reduceIte]
                  split_ifs with hc
                  · exfalso
                    have hvx : v₁ x = v₂ x := by
                      have hx := hc.2.2.2
                      revert hx
                      cases a₁ <;> cases v₁ x <;> cases v₂ x <;> decide
                    exact hnot ⟨hc.1, hc.2.1, hc.2.2.1, hvx⟩
                  · simp
              · intro q _ hq; simp [hq]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro v _ hv; simp [Ne.symm hv]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro b _ hb; simp [Ne.symm hb]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro a _ ha; simp [Ne.symm ha]
        · intro hm; exact (hm (Finset.mem_univ _)).elim }
  let D' : QuantumChannel (teleportFRoutingProtocol f).M' Bool := D
  refine ⟨D', hdec _ D' fun M => ?_⟩
  rw [apply_firstRoundChannelBob_of_decomp (teleportFRoutingProtocol f) x y _ _ _
      (pureState_maxEntangled_decomp (X → Bool)),
    map_sum]
  ext q₁ q₂
  rw [Matrix.sum_apply]
  have hterm : ∀ p : (X → Bool) × (X → Bool),
      (D.apply ((Fintype.card (X → Bool) : ℂ)⁻¹ •
        (((teleportFRoutingProtocol f).aliceToBob x).apply (M ⊗ₖ single p.1 p.2 1) ⊗ₖ
          ((teleportFRoutingProtocol f).bobToBob y).apply (single p.1 p.2 1)))) q₁ q₂ =
      if Function.update p.1 x false = Function.update p.2 x false ∧
          xor q₁ (p.1 x) = xor q₂ (p.2 x) then
        (Fintype.card (X → Bool) : ℂ)⁻¹ * M q₁ q₂
      else 0 := by
    intro ⟨u₁, u₂⟩
    let A_mat : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
      ((teleportFRoutingProtocol f).aliceToBob x).apply (M ⊗ₖ single u₁ u₂ (1 : ℂ))
    let B_mat : Matrix (X → Bool) (X → Bool) ℂ :=
      ((teleportFRoutingProtocol f).bobToBob y).apply (single u₁ u₂ (1 : ℂ))
    change (D.apply ((Fintype.card (X → Bool) : ℂ)⁻¹ • (A_mat ⊗ₖ B_mat))) q₁ q₂ = _
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, apply_eq, Matrix.sum_apply, ← idxE.sum_comp]
    have hA : ∀ (a₁ b₁ a₂ b₂ : Bool),
        A_mat (a₁, b₁) (a₂, b₂) =
        if a₁ = a₂ ∧ b₁ = b₂ ∧
            Function.update u₁ x false = Function.update u₂ x false then
          (2 : ℂ)⁻¹ * phaseBit b₁ (xor a₁ (u₁ x)) * phaseBit b₁ (xor a₁ (u₂ x)) *
            M (xor a₁ (u₁ x)) (xor a₁ (u₂ x))
        else 0 := by
      intro a₁ b₁ a₂ b₂
      dsimp only [A_mat]
      rw [NLQCProtocol.apply_aliceToBob]
      let V : Matrix ((Bool × Bool × (X → Bool)) × (Bool × Bool)) (Bool × (X → Bool)) ℂ :=
        Matrix.of fun out inp =>
          if out.1.1 = xor inp.1 (inp.2 x) ∧ out.2.1 = xor inp.1 (inp.2 x) ∧
              out.1.2.1 = out.2.2 ∧ out.1.2.2 = Function.update inp.2 x false then
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * phaseBit out.2.2 inp.1
          else 0
      have hV : ((teleportFRoutingProtocol f).alice x).apply (M ⊗ₖ single u₁ u₂ (1 : ℂ)) =
          V * (M ⊗ₖ single u₁ u₂ (1 : ℂ)) * Vᴴ := by
        change (ofIsometry V _).apply _ = _
        exact apply_ofIsometry V _ _
      change Cslib.Quantum.partialTraceLeft
          (((teleportFRoutingProtocol f).alice x).apply (M ⊗ₖ single u₁ u₂ (1 : ℂ)))
          (a₁, b₁) (a₂, b₂) = _
      rw [hV]
      change Cslib.Quantum.partialTraceLeft (V * (M ⊗ₖ single u₁ u₂ (1 : ℂ)) * Vᴴ)
          (a₁, b₁) (a₂, b₂) = _
      rw [Cslib.Quantum.partialTraceLeft_apply]
      simp only [Matrix.mul_apply, conjTranspose_apply, V, of_apply, kroneckerMap_apply,
        single_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single b₁]
        · rw [Finset.sum_eq_single (Function.update u₁ x false)]
          · rw [Finset.sum_eq_single (xor a₁ (u₂ x))]
            · rw [Finset.sum_eq_single u₂]
              · rw [Finset.sum_eq_single (xor a₁ (u₁ x))]
                · rw [Finset.sum_eq_single u₁]
                  · have hx1 : xor (xor a₁ (u₁ x)) (u₁ x) = a₁ := by
                      cases a₁ <;> cases u₁ x <;> rfl
                    have hx2 : xor (xor a₁ (u₂ x)) (u₂ x) = a₁ := by
                      cases a₁ <;> cases u₂ x <;> rfl
                    simp only [hx1, hx2, ↓reduceIte, true_and, and_true, mul_one]
                    by_cases hc : a₁ = a₂ ∧ b₁ = b₂ ∧
                        Function.update u₁ x false = Function.update u₂ x false
                    · rcases hc with ⟨rfl, rfl, hup⟩
                      simp only [hup, ↓reduceIte, and_self, star_mul', RCLike.star_def,
                        Complex.conj_ofReal, star_phaseBit]
                      calc
                        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * phaseBit b₁ (xor a₁ (u₁ x)) *
                            M (xor a₁ (u₁ x)) (xor a₁ (u₂ x)) *
                            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * phaseBit b₁ (xor a₁ (u₂ x)))
                            = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                                phaseBit b₁ (xor a₁ (u₁ x)) * phaseBit b₁ (xor a₁ (u₂ x)) *
                                M (xor a₁ (u₁ x)) (xor a₁ (u₂ x)) := by ring
                        _ = _ := by rw [hinv_two]
                    · simp only [hc, ↓reduceIte]
                      split_ifs with h1
                      · exfalso; exact hc ⟨h1.1.symm, h1.2.1, h1.2.2⟩
                      · simp
                  · intro u _ hu; simp [Ne.symm hu]
                  · intro hm; exact (hm (Finset.mem_univ _)).elim
                · intro q _ hq
                  have hne : a₁ ≠ xor q (u₁ x) := fun h => hq (by
                    revert h; cases a₁ <;> cases q <;> cases u₁ x <;> decide)
                  refine Finset.sum_eq_zero fun v _ => ?_
                  by_cases hv : v = u₁
                  · subst hv; simp [hne]
                  · simp [Ne.symm hv]
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              · intro u _ hu; simp [Ne.symm hu]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro q _ hq
              have hne : a₁ ≠ xor q (u₂ x) := fun h => hq (by
                revert h; cases a₁ <;> cases q <;> cases u₂ x <;> decide)
              refine Finset.sum_eq_zero fun v _ => ?_
              by_cases hv : v = u₂
              · subst hv; simp [hne]
              · rw [Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun v' _ => by
                  simp [Ne.symm hv], zero_mul]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro r _ hr
            refine Finset.sum_eq_zero fun q₂ _ => Finset.sum_eq_zero fun v₂ _ => ?_
            rw [Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun v₁ _ => by
              by_cases hv : v₁ = u₁
              · subst hv; simp [hr]
              · simp [Ne.symm hv], zero_mul]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro b _ hb
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun q₂ _ =>
            Finset.sum_eq_zero fun v₂ _ => ?_
          rw [Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun v₁ _ => by
            simp [hb], zero_mul]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ =>
          Finset.sum_eq_zero fun q₂ _ => Finset.sum_eq_zero fun v₂ _ => ?_
        rw [Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun v₁ _ => by
          by_cases h1 : a₁ = xor q₁ (v₁ x)
          · have h2 : a ≠ xor q₁ (v₁ x) := fun h => ha (h.trans h1.symm)
            simp [h1, h2]
          · simp [h1], zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    let g0 (u : X → Bool) : X → Bool := fun x' => if f (x', y) then false else u x'
    let g1 (u : X → Bool) : X → Bool := fun x' => if f (x', y) then u x' else false
    have hB : ∀ (v₁ v₂ : X → Bool),
        B_mat v₁ v₂ =
        if g0 u₁ = g0 u₂ ∧ v₁ = g1 u₁ ∧ v₂ = g1 u₂ then 1 else 0 := by
      intro v₁ v₂
      dsimp only [B_mat]
      rw [NLQCProtocol.apply_bobToBob]
      let W : Matrix ((X → Bool) × (X → Bool)) (X → Bool) ℂ :=
        Matrix.of fun out v =>
          if out.1 = (fun x' => if f (x', y) then false else v x') ∧
              out.2 = (fun x' => if f (x', y) then v x' else false) then 1 else 0
      have hW : ((teleportFRoutingProtocol f).bob y).apply (single u₁ u₂ (1 : ℂ)) =
          W * single u₁ u₂ (1 : ℂ) * Wᴴ := by
        change (ofIsometry W _).apply _ = _
        exact apply_ofIsometry W _ _
      change Cslib.Quantum.partialTraceLeft
          (((teleportFRoutingProtocol f).bob y).apply (single u₁ u₂ (1 : ℂ))) v₁ v₂ = _
      rw [hW]
      change Cslib.Quantum.partialTraceLeft (W * single u₁ u₂ (1 : ℂ) * Wᴴ) v₁ v₂ = _
      rw [Cslib.Quantum.partialTraceLeft_apply]
      simp only [Matrix.mul_apply, conjTranspose_apply, W, of_apply, single_apply]
      rw [Finset.sum_eq_single (g0 u₁)]
      · rw [Finset.sum_eq_single u₂]
        · rw [Finset.sum_eq_single u₁]
          · dsimp only [g0, g1]
            simp only [↓reduceIte, and_self, mul_one]
            by_cases hc : (fun x' => if f (x', y) = true then false else u₁ x') =
                  (fun x' => if f (x', y) = true then false else u₂ x') ∧
                v₁ = (fun x' => if f (x', y) = true then u₁ x' else false) ∧
                v₂ = (fun x' => if f (x', y) = true then u₂ x' else false)
            · rcases hc with ⟨hg0, rfl, rfl⟩; simp
            · simp only [hc, ↓reduceIte]
              split_ifs with h1 h2
              · exfalso; exact hc ⟨h2.1, h1.2, h2.2⟩
              · simp
              · simp
              · simp
          · intro u _ hu; simp [Ne.symm hu]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro u _ hu; simp [Ne.symm hu]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro w _ hw
        refine Finset.sum_eq_zero fun v₂' _ => ?_
        rw [Finset.sum_eq_zero fun v₁' _ => by
          by_cases hv : v₁' = u₁
          · subst hv
            have hne : ¬ (w = (fun x' => if f (x', y) = true then false else v₁' x') ∧
                v₁ = (fun x' => if f (x', y) = true then v₁' x' else false)) := fun h => hw h.1
            simp only [hne, ↓reduceIte, zero_mul]
          · simp [Ne.symm hv], zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    change (Fintype.card (X → Bool) : ℂ)⁻¹ *
        ∑ t : Bool × Bool × (X → Bool),
          (D.kraus (idxE t) * (A_mat ⊗ₖ B_mat) * (D.kraus (idxE t))ᴴ) q₁ q₂ = _
    have hK : ∀ t : Bool × Bool × (X → Bool),
        D.kraus (idxE t) = Matrix.of fun q m' =>
          if m'.1.1 = t.1 ∧ m'.1.2 = t.2.1 ∧
              Function.update m'.2 x false = t.2.2 ∧ q = xor t.1 (m'.2 x) then
            phaseBit t.2.1 q
          else 0 := fun t => by simp [D]
    have hMul : ∀ (a b : Bool) (vR : X → Bool),
        (D.kraus (idxE (a, b, vR)) * (A_mat ⊗ₖ B_mat) *
          (D.kraus (idxE (a, b, vR)))ᴴ) q₁ q₂ =
        ∑ a₂ : Bool, ∑ b₂ : Bool, ∑ v₂ : X → Bool,
          (∑ a₁ : Bool, ∑ b₁ : Bool, ∑ v₁ : X → Bool,
            (if a₁ = a ∧ b₁ = b ∧ Function.update v₁ x false = vR ∧
                q₁ = xor a (v₁ x) then phaseBit b q₁ else 0) *
            ((if a₁ = a₂ ∧ b₁ = b₂ ∧
                Function.update u₁ x false = Function.update u₂ x false then
              (2 : ℂ)⁻¹ * phaseBit b₁ (xor a₁ (u₁ x)) * phaseBit b₁ (xor a₁ (u₂ x)) *
                M (xor a₁ (u₁ x)) (xor a₁ (u₂ x)) else 0) *
            (if g0 u₁ = g0 u₂ ∧ v₁ = g1 u₁ ∧ v₂ = g1 u₂ then 1 else 0))) *
          star (if a₂ = a ∧ b₂ = b ∧ Function.update v₂ x false = vR ∧
              q₂ = xor a (v₂ x) then phaseBit b q₂ else 0) := fun a b vR => by
      rw [hK (a, b, vR), Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, kroneckerMap_apply,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ =>
        Finset.sum_congr rfl fun v₂ _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun v₁ _ => ?_
      rw [hA a₁ b₁ a₂ b₂, hB v₁ v₂]
    have hsum :
        ∑ t : Bool × Bool × (X → Bool),
          (D.kraus (idxE t) * (A_mat ⊗ₖ B_mat) * (D.kraus (idxE t))ᴴ) q₁ q₂ =
        ∑ a : Bool, ∑ b : Bool, ∑ vR : X → Bool,
          ∑ a₂ : Bool, ∑ b₂ : Bool, ∑ v₂ : X → Bool,
            (∑ a₁ : Bool, ∑ b₁ : Bool, ∑ v₁ : X → Bool,
              (if a₁ = a ∧ b₁ = b ∧ Function.update v₁ x false = vR ∧
                  q₁ = xor a (v₁ x) then phaseBit b q₁ else 0) *
              ((if a₁ = a₂ ∧ b₁ = b₂ ∧
                  Function.update u₁ x false = Function.update u₂ x false then
                (2 : ℂ)⁻¹ * phaseBit b₁ (xor a₁ (u₁ x)) * phaseBit b₁ (xor a₁ (u₂ x)) *
                  M (xor a₁ (u₁ x)) (xor a₁ (u₂ x)) else 0) *
              (if g0 u₁ = g0 u₂ ∧ v₁ = g1 u₁ ∧ v₂ = g1 u₂ then 1 else 0))) *
            star (if a₂ = a ∧ b₂ = b ∧ Function.update v₂ x false = vR ∧
                q₂ = xor a (v₂ x) then phaseBit b q₂ else 0) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun vR _ => hMul a b vR
    have hg1_x : ∀ u : X → Bool, g1 u x = u x := fun u => by simp [g1, hxy]
    have hup_implies_g0 : Function.update u₁ x false = Function.update u₂ x false →
        g0 u₁ = g0 u₂ := by
      intro hup; funext z
      by_cases hz : z = x
      · subst hz; simp [g0, hxy]
      · have hEq : u₁ z = u₂ z := by simpa [hz] using congrFun hup z
        simp [g0, hEq]
    have hup_implies_g1 : Function.update u₁ x false = Function.update u₂ x false →
        Function.update (g1 u₁) x false = Function.update (g1 u₂) x false := by
      intro hup; funext z
      by_cases hz : z = x
      · subst hz; simp
      · have hEq : u₁ z = u₂ z := by simpa [hz] using congrFun hup z
        simp [hz, g1, hEq]
    rw [hsum, eval_teleport_bob_sum x M q₁ q₂ u₁ u₂ g0 g1 hg1_x hup_implies_g0 hup_implies_g1]
    split_ifs <;> simp
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun u₁ _ =>
    Finset.sum_congr rfl fun u₂ _ => hterm (u₁, u₂)).trans ?_
  simp_rw [sum_teleport_unique, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  rw [mul_inv_cancel₀ hcard_ne, one_mul]

/-- The explicit teleportation protocol `teleportFRoutingProtocol f` is `(0, 0)`-diamond-correct
for every Boolean function `f : X × Y → Bool`. -/
theorem isFRoutingDiamondCorrect_teleport {X Y : Type} [Fintype X] [DecidableEq X]
    (f : X × Y → Bool) :
    IsFRoutingDiamondCorrect (teleportFRoutingProtocol f) f 0 0 :=
  ⟨isFRoutingDiamondCorrect_teleport_alice f, isFRoutingDiamondCorrect_teleport_bob f⟩

/-- Every Boolean function `f : X × Y → Bool` on finite `X` admits a `(0, 0)`-correct qubit
`f`-routing protocol (ensuring all `fRoutingCost` infima are taken over nonempty sets). -/
theorem exists_fRoutingCorrect_zero_zero {X Y : Type} [Finite X] (f : X × Y → Bool) :
    ∃ P : NLQCProtocol X Y Bool, IsFRoutingCorrect P f 0 0 := by
  classical
  let : Fintype X := Fintype.ofFinite X
  exact ⟨teleportFRoutingProtocol f,
    isFRoutingCorrect_of_diamond (le_refl 0) (le_refl 0) (isFRoutingDiamondCorrect_teleport f)⟩

end TeleportationProtocol

end Papers.arxiv_2402_18647
