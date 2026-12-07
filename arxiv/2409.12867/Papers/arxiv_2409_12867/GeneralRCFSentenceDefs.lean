module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahagn Aslanyan, "Complex solutions of
   polynomial equations on the unit circle", arXiv:2409.12867, https://arxiv.org/abs/2409.12867v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12867.Defs
public import Papers.arxiv_2409_12867.RCFSentence

import PaperLib.AlgebraicGeometry.Variety.AffineZariski
import PaperLib.AlgebraicGeometry.Variety.ComplexEuclideanDensity

/-!
# Syntax Definitions and Combinatorics for General `RCF` Witnesses (`arXiv:2409.12867v1`, Prop. 3.3)

This module defines the first-order ordered-ring formulas and sentences witnessing both Zariski
non-density (`negWitnessSentence`) and Zariski density (`posWitnessSentence`) for an arbitrary
`ℚ(i)`-polynomial system `(n, P) : ℕ × List QIPoly`, together with exponent-box polynomial
representations and dimension helpers used by the semantic equivalence proofs.
-/

public section

namespace Papers.arxiv_2409_12867

open AlgebraicGeometry FirstOrder FirstOrder.Language FirstOrder.OrderedRing FirstOrder.Ring Set

section GeneralWitnessSentences

/-- All exponent lists of length `v` with every entry `≤ D`. -/
def expsBox : ℕ → ℕ → List (List ℕ)
  | 0, _ => [ [] ]
  | v + 1, D => (List.range (D + 1)).flatMap fun d ↦ (expsBox v D).map fun tl ↦ d :: tl

/-- All exponent lists of length `d + 1` with first `d` entries `≤ D` and last entry `≤ m`. -/
def expsBoxTU (d D m : ℕ) : List (List ℕ) :=
  (expsBox d D).flatMap fun t ↦ (List.range (m + 1)).map fun k ↦ t ++ [k]

/-- Complex polynomial evaluation term `∑_{j} c_j · z^{exps[j]}` in `lOring`, reading `exps.length`
complex coefficients at `coeffOffset` and `v` complex variables at `varOffset`. -/
def evalCpxPolyTerm {k : ℕ} (v coeffOffset varOffset : ℕ)
    (exps : List (List ℕ)) (hc : coeffOffset + 2 * exps.length ≤ k)
    (hv : varOffset + 2 * v ≤ k) :
    lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k) :=
  (exps.foldl
    (fun (st : ℕ × (lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k))) e ↦
      if hst : st.1 < exps.length then
        let c : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k) :=
          (rVarTerm ⟨coeffOffset + 2 * st.1, by omega⟩,
           rVarTerm ⟨coeffOffset + 2 * st.1 + 1, by omega⟩)
        let mon := monomialCpxTerm v varOffset hv e
        let cm := cpxMulTerm c mon
        (st.1 + 1, (rAddTerm st.2.1 cm.1, rAddTerm st.2.2 cm.2))
      else (st.1 + 1, st.2))
    (0, (rZeroTerm, rZeroTerm))).2

/-- Leading `U^m`-coefficient evaluation term `∑_{j : e_j[d] = m} c_j · T^{e_j[0..d-1]}`. -/
def evalLeadTerm {k : ℕ} (d coeffOffset varOffset m : ℕ)
    (exps : List (List ℕ)) (hc : coeffOffset + 2 * exps.length ≤ k)
    (hv : varOffset + 2 * d ≤ k) :
    lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k) :=
  (exps.foldl
    (fun (st : ℕ × (lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k))) e ↦
      if hst : st.1 < exps.length then
        if e.getD d 0 = m then
          let c : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k) :=
            (rVarTerm ⟨coeffOffset + 2 * st.1, by omega⟩,
             rVarTerm ⟨coeffOffset + 2 * st.1 + 1, by omega⟩)
          let mon := monomialCpxTerm d varOffset hv (e.take d)
          let cm := cpxMulTerm c mon
          (st.1 + 1, (rAddTerm st.2.1 cm.1, rAddTerm st.2.2 cm.2))
        else (st.1 + 1, st.2)
      else (st.1 + 1, st.2))
    (0, (rZeroTerm, rZeroTerm))).2

/-- Formula asserting that all non-constant coefficients (where `e ≠ replicate v 0`) are `0`. -/
def isConstCpxPolyFormula {k : ℕ} (v coeffOffset : ℕ) (exps : List (List ℕ))
    (hc : coeffOffset + 2 * exps.length ≤ k) : lOring.BoundedFormula Empty k :=
  (exps.foldl
    (fun (st : ℕ × lOring.BoundedFormula Empty k) e ↦
      if hst : st.1 < exps.length then
        if e = List.replicate v 0 then (st.1 + 1, st.2)
        else
          let cz :=
            (rVarTerm ⟨coeffOffset + 2 * st.1, by omega⟩ =' rZeroTerm) ⊓
            (rVarTerm ⟨coeffOffset + 2 * st.1 + 1, by omega⟩ =' rZeroTerm)
          (st.1 + 1, st.2 ⊓ cz)
      else (st.1 + 1, st.2))
    (0, ⊤)).2

/-- Formula asserting `p = 0` for a complex term pair `p = (re, im)`. -/
def cpxZeroFormula {k : ℕ}
    (p : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) :
    lOring.BoundedFormula Empty k :=
  (p.1 =' rZeroTerm) ⊓ (p.2 =' rZeroTerm)

/-- Formula asserting `p = q` for complex term pairs `p, q`. -/
def cpxEqFormula {k : ℕ}
    (p q : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) :
    lOring.BoundedFormula Empty k :=
  (p.1 =' q.1) ⊓ (p.2 =' q.2)

/-- First-order `RCF` sentence witnessing `¬ ZariskiDenseIn (V ∩ 𝕊₁^n) V` via a separating
polynomial `q` supported on `exps : List (List ℕ)`. -/
def negWitnessSentence (n : ℕ) (P : List QIPoly) (exps : List (List ℕ)) :
    lOring.Sentence :=
  let m := exps.length
  let k₀ := 2 * m
  let k₁ := k₀ + 2 * n
  let qTerm := evalCpxPolyTerm (k := k₁) n 0 k₀ exps (by omega) (by omega)
  let z_V := varietyFormula (k := k₁) n k₀ (by omega) P
  let z_T := unitTorusFormula (k := k₁) k₀ n (by omega)
  let van_on_torus := iterAll (k := k₀) (m := 2 * n) ((z_V ⊓ z_T).imp (cpxZeroFormula qTerm))
  let nonvan_on_V := iterEx (k := k₀) (m := 2 * n) (z_V ⊓ (cpxZeroFormula qTerm).not)
  iterEx0 (van_on_torus ⊓ nonvan_on_V)

/-- Number of real coefficient variables needed for a component specification `(coords, D, m)`. -/
def compVarCount (n : ℕ) (s : List ℕ × ℕ × ℕ) : ℕ :=
  let d := s.1.length
  let lt := (expsBox d s.2.1).length
  let ltu := (expsBoxTU d s.2.1 s.2.2).length
  2 * ltu + 2 * lt + 2 * n * ltu

lemma compVarCount_def (n : ℕ) (s : List ℕ × ℕ × ℕ) :
    compVarCount n s =
      let d := s.1.length
      let lt := (expsBox d s.2.1).length
      let ltu := (expsBoxTU d s.2.1 s.2.2).length
      2 * ltu + 2 * lt + 2 * n * ltu := by rfl

/-- Computable validity check on a component specification `(coords, D, m)`. -/
def validCompSpecBool (n : ℕ) (s : List ℕ × ℕ × ℕ) : Bool :=
  s.1.Nodup && s.1.all (fun c ↦ decide (c < n)) && decide (1 ≤ s.2.2) && decide (s.2.2 ≤ s.2.1)

/-- Squared-norm `∑_{j=0}^{n-1} |h(T) · z_j - g_j(T, U)|²` as an `lOring` term. -/
def sumSqRatDiffTerm {k : ℕ} (n d zOff hOff gBaseOff tuOff : ℕ)
    (expsT expsTU : List (List ℕ))
    (hz : zOff + 2 * n ≤ k)
    (hh : hOff + 2 * expsT.length ≤ k)
    (hg : gBaseOff + 2 * n * expsTU.length ≤ k)
    (htu : tuOff + 2 * (d + 1) ≤ k) : lOring.Term (Empty ⊕ Fin k) :=
  ((List.range n).foldl
    (fun (acc : lOring.Term (Empty ⊕ Fin k)) j ↦
      if hj : j < n then
        let zj : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k) :=
          (rVarTerm ⟨zOff + 2 * j, by omega⟩, rVarTerm ⟨zOff + 2 * j + 1, by omega⟩)
        let hT := evalCpxPolyTerm (k := k) d hOff tuOff expsT hh (by omega)
        let gj := evalCpxPolyTerm (k := k) (d + 1) (gBaseOff + 2 * j * expsTU.length) tuOff
          expsTU (by
            have hmul : (2 * j + 2) * expsTU.length ≤ (2 * n) * expsTU.length :=
              Nat.mul_le_mul_right _ (by omega)
            nlinarith) htu
        let hz_j := cpxMulTerm hT zj
        let diffRe := rAddTerm hz_j.1 (rNegTerm gj.1)
        let diffIm := rAddTerm hz_j.2 (rNegTerm gj.2)
        rAddTerm acc (rAddTerm (rMulTerm diffRe diffRe) (rMulTerm diffIm diffIm))
      else acc)
    rZeroTerm)

/-- Formula asserting `z ∈ closure (rationalImage F h g)` for component `s` at `coeffOff` and
point `z` at `zOff`. -/
def memClosureCFormula {k : ℕ} (n coeffOff zOff : ℕ) (s : List ℕ × ℕ × ℕ)
    (hc : coeffOff + compVarCount n s ≤ k) (hz : zOff + 2 * n ≤ k) :
    lOring.BoundedFormula Empty k :=
  let d := s.1.length
  let expsT := expsBox d s.2.1
  let expsTU := expsBoxTU d s.2.1 s.2.2
  let ltu := expsTU.length
  let lt := expsT.length
  let FOff := coeffOff
  let hOff := coeffOff + 2 * ltu
  let gBaseOff := hOff + 2 * lt
  let k₁ := k + 1
  let k₂ := k₁ + 2 * (d + 1)
  let epsTerm := rVarTerm (k := k₁) ⟨k, by omega⟩
  let epsPos := rLtFormula (k := k₁) rZeroTerm epsTerm
  let hc' : coeffOff + (2 * ltu + 2 * lt + 2 * n * ltu) ≤ k := by
    rw [compVarCount_def] at hc; exact hc
  let FTerm := evalCpxPolyTerm (k := k₂) (d + 1) FOff k₁ expsTU
    (by dsimp [FOff, k₂, k₁]; omega) (by dsimp [k₂]; omega)
  let hTerm := evalCpxPolyTerm (k := k₂) d hOff k₁ expsT
    (by dsimp [hOff, k₂, k₁]; omega) (by dsimp [k₂]; omega)
  let hNormSq := rAddTerm (rMulTerm hTerm.1 hTerm.1) (rMulTerm hTerm.2 hTerm.2)
  let sumSq := sumSqRatDiffTerm (k := k₂) n d zOff hOff gBaseOff k₁ expsT expsTU
    (by dsimp [k₂, k₁]; omega) (by dsimp [hOff, k₂, k₁]; omega)
    (by dsimp [gBaseOff, hOff, k₂, k₁, ltu] at hc' ⊢; omega) (by dsimp [k₂]; omega)
  let distLt := rLtFormula (k := k₂) sumSq (rMulTerm (rVarTerm ⟨k, by omega⟩) hNormSq)
  let exTU := iterEx (k := k₁) (m := 2 * (d + 1))
    ((cpxZeroFormula FTerm ⊓ (cpxZeroFormula hTerm).not) ⊓ distLt)
  iterAll (k := k) (m := 1) (epsPos.imp exTU)

/-- Squared-norm `∑_{i=0}^{d-1} |z_i - x_{coords[i]}|²` at general offsets `xOff`, `zOff`. -/
def sumSqCoordProjTerm {k : ℕ} (n d xOff zOff : ℕ) (hx : xOff + 2 * n ≤ k)
    (hz : zOff + 2 * d ≤ k) (coords : List ℕ) : lOring.Term (Empty ⊕ Fin k) :=
  (coords.foldl
    (fun (st : ℕ × lOring.Term (Empty ⊕ Fin k)) c ↦
      if h : st.1 < d ∧ c < n then
        let dx := rAddTerm (rVarTerm ⟨zOff + 2 * st.1, by omega⟩)
          (rNegTerm (rVarTerm ⟨xOff + 2 * c, by omega⟩))
        let dy := rAddTerm (rVarTerm ⟨zOff + 2 * st.1 + 1, by omega⟩)
          (rNegTerm (rVarTerm ⟨xOff + 2 * c + 1, by omega⟩))
        (st.1 + 1, rAddTerm st.2 (rAddTerm (rMulTerm dx dx) (rMulTerm dy dy)))
      else (st.1 + 1, st.2))
    (0, rZeroTerm)).2

/-- Formula `∀ i < d, y_{coords[i]} = z_i` at general offsets `yOff`, `zOff`. -/
def projEqCoordProjFormula {k : ℕ} (n d yOff zOff : ℕ) (hy : yOff + 2 * n ≤ k)
    (hz : zOff + 2 * d ≤ k) (coords : List ℕ) : lOring.BoundedFormula Empty k :=
  (coords.foldl
    (fun (st : ℕ × lOring.BoundedFormula Empty k) c ↦
      if h : st.1 < d ∧ c < n then
        let eqRe := rVarTerm ⟨yOff + 2 * c, by omega⟩ =' rVarTerm ⟨zOff + 2 * st.1, by omega⟩
        let eqIm :=
          rVarTerm ⟨yOff + 2 * c + 1, by omega⟩ =' rVarTerm ⟨zOff + 2 * st.1 + 1, by omega⟩
        (st.1 + 1, st.2 ⊓ (eqRe ⊓ eqIm))
      else (st.1 + 1, st.2))
    (0, ⊤)).2

/-- Formula asserting all hypersurface, irreducibility, projection, `C_s ⊆ V`, and
`localTorusDensitySumSqCond` conditions on a component `s = (coords, D, m)` at `coeffOff`. -/
def compValidFormula {k : ℕ} (n : ℕ) (P : List QIPoly) (coeffOff : ℕ)
    (s : List ℕ × ℕ × ℕ) (hc : coeffOff + compVarCount n s ≤ k) :
    lOring.BoundedFormula Empty k :=
  let d := s.1.length
  let D := s.2.1
  let m := s.2.2
  let expsT := expsBox d D
  let expsTU := expsBoxTU d D m
  let ltu := expsTU.length
  let lt := expsT.length
  let FOff := coeffOff
  let hOff := coeffOff + 2 * ltu
  let gBaseOff := hOff + 2 * lt
  let hc' : coeffOff + (2 * ltu + 2 * lt + 2 * n * ltu) ≤ k := by
    rw [compVarCount_def] at hc; exact hc
  -- (1) `h ≠ 0`
  let k_T := k + 2 * d
  let hTerm_T := evalCpxPolyTerm (k := k_T) d hOff k expsT
    (by dsimp [hOff, k_T]; omega) (by dsimp [k_T]; omega)
  let hNonzero := iterEx (k := k) (m := 2 * d) (cpxZeroFormula hTerm_T).not
  -- (2) `∀ T, h(T) ≠ 0 → a_m(T) ≠ 0`
  let leadTerm_T := evalLeadTerm (k := k_T) d FOff k m expsTU
    (by dsimp [FOff, k_T]; omega) (by dsimp [k_T]; omega)
  let leadNonzero := iterAll (k := k) (m := 2 * d)
    ((cpxZeroFormula hTerm_T).not.imp (cpxZeroFormula leadTerm_T).not)
  -- (3) `F` irreducible
  let k_AB := k + (2 * ltu + 2 * ltu)
  let k_ABTU := k_AB + 2 * (d + 1)
  let FTerm_AB := evalCpxPolyTerm (k := k_ABTU) (d + 1) FOff k_AB expsTU
    (by dsimp [FOff, k_ABTU, k_AB]; omega) (by dsimp [k_ABTU]; omega)
  let ATerm_AB := evalCpxPolyTerm (k := k_ABTU) (d + 1) k k_AB expsTU
    (by dsimp [k_ABTU, k_AB]; omega) (by dsimp [k_ABTU]; omega)
  let BTerm_AB := evalCpxPolyTerm (k := k_ABTU) (d + 1) (k + 2 * ltu) k_AB expsTU
    (by dsimp [k_ABTU, k_AB]; omega) (by dsimp [k_ABTU]; omega)
  let allTU_eq := iterAll (k := k_AB) (m := 2 * (d + 1))
    (cpxEqFormula FTerm_AB (cpxMulTerm ATerm_AB BTerm_AB))
  let isConstA := isConstCpxPolyFormula (k := k_AB) (d + 1) k expsTU (by dsimp [k_AB]; omega)
  let isConstB := isConstCpxPolyFormula (k := k_AB) (d + 1) (k + 2 * ltu) expsTU
    (by dsimp [k_AB]; omega)
  let F_irred := iterAll (k := k) (m := 2 * ltu + 2 * ltu)
    (allTU_eq.imp (isConstA ⊔ isConstB))
  -- (4) `∀ i < d, ∀ (T, U), g_{coords[i]}(T, U) = h(T) * T_i`
  let k_TU := k + 2 * (d + 1)
  let hTerm_TU := evalCpxPolyTerm (k := k_TU) d hOff k expsT
    (by dsimp [hOff, k_TU]; omega) (by dsimp [k_TU]; omega)
  let gCoordProj := (s.1.foldl
    (fun (st : ℕ × lOring.BoundedFormula Empty k) c ↦
      if hst : st.1 < d ∧ c < n then
        let gcTerm := evalCpxPolyTerm (k := k_TU) (d + 1) (gBaseOff + 2 * c * ltu) k expsTU
          (by
            have hmul : (2 * c + 2) * ltu ≤ (2 * n) * ltu :=
              Nat.mul_le_mul_right _ (by omega)
            dsimp [gBaseOff, hOff, k_TU]; nlinarith) (by dsimp [k_TU]; omega)
        let Ti : lOring.Term (Empty ⊕ Fin k_TU) × lOring.Term (Empty ⊕ Fin k_TU) :=
          (rVarTerm ⟨k + 2 * st.1, by omega⟩, rVarTerm ⟨k + 2 * st.1 + 1, by omega⟩)
        let eqAll := iterAll (k := k) (m := 2 * (d + 1))
          (cpxEqFormula gcTerm (cpxMulTerm hTerm_TU Ti))
        (st.1 + 1, st.2 ⊓ eqAll)
      else (st.1 + 1, st.2))
    (0, ⊤)).2
  -- (5) `C ⊆ V`
  let FTerm_TU := evalCpxPolyTerm (k := k_TU) (d + 1) FOff k expsTU
    (by dsimp [FOff, k_TU]; omega) (by dsimp [k_TU]; omega)
  let k_TUZ := k_TU + 2 * n
  let hTerm_TUZ := evalCpxPolyTerm (k := k_TUZ) d hOff k expsT
    (by dsimp [hOff, k_TUZ, k_TU]; omega) (by dsimp [k_TUZ, k_TU]; omega)
  let z_in_V := varietyFormula (k := k_TUZ) n k_TU (by omega) P
  let z_eq_g := ((List.range n).foldl
    (fun (φ : lOring.BoundedFormula Empty k_TUZ) j ↦
      if hj : j < n then
        let zj : lOring.Term (Empty ⊕ Fin k_TUZ) × lOring.Term (Empty ⊕ Fin k_TUZ) :=
          (rVarTerm ⟨k_TU + 2 * j, by omega⟩, rVarTerm ⟨k_TU + 2 * j + 1, by omega⟩)
        let gj := evalCpxPolyTerm (k := k_TUZ) (d + 1) (gBaseOff + 2 * j * ltu) k expsTU
          (by
            have hmul : (2 * j + 2) * ltu ≤ (2 * n) * ltu :=
              Nat.mul_le_mul_right _ (by omega)
            dsimp [gBaseOff, hOff, k_TUZ, k_TU]; nlinarith) (by dsimp [k_TUZ, k_TU]; omega)
        φ ⊓ cpxEqFormula (cpxMulTerm hTerm_TUZ zj) gj
      else φ)
    ⊤)
  let ex_z_in_V := iterEx (k := k_TU) (m := 2 * n) (z_in_V ⊓ z_eq_g)
  let subsetV := iterAll (k := k) (m := 2 * (d + 1))
    ((cpxZeroFormula FTerm_TU ⊓ (cpxZeroFormula hTerm_TU).not).imp ex_z_in_V)
  -- (6) `localTorusDensitySumSqCond κ (closure C)`
  let k_x := k + (2 * n + 1)
  let k_xz := k_x + 2 * d
  let k_xzy := k_xz + 2 * n
  let x₀_W := memClosureCFormula (k := k_x) n coeffOff k s (by omega) (by omega)
  let x₀_T := unitTorusFormula (k := k_x) k n (by omega)
  let deltaPos := rLtFormula (k := k_x) rZeroTerm (rVarTerm ⟨k + 2 * n, by omega⟩)
  let z_T := unitTorusFormula (k := k_xz) k_x d (by omega)
  let distLt := rLtFormula (k := k_xz)
    (sumSqCoordProjTerm (k := k_xz) n d k k_x (by omega) (by omega) s.1)
    (rVarTerm ⟨k + 2 * n, by omega⟩)
  let y_W := memClosureCFormula (k := k_xzy) n coeffOff k_xz s (by omega) (by omega)
  let y_T := unitTorusFormula (k := k_xzy) k_xz n (by omega)
  let y_proj := projEqCoordProjFormula (k := k_xzy) n d k_xz k_x (by omega) (by omega) s.1
  let ex_y := iterEx (k := k_xz) (m := 2 * n) ((y_W ⊓ y_T) ⊓ y_proj)
  let all_z := iterAll (k := k_x) (m := 2 * d) ((z_T ⊓ distLt).imp ex_y)
  let localTorus := iterEx (k := k) (m := 2 * n + 1)
    (((x₀_W ⊓ x₀_T) ⊓ deltaPos) ⊓ all_z)
  ((((hNonzero ⊓ leadNonzero) ⊓ F_irred) ⊓ gCoordProj) ⊓ subsetV) ⊓ localTorus

/-- Total number of real coefficient variables for `specs`. -/
def totalCompVars (n : ℕ) (specs : List (List ℕ × ℕ × ℕ)) : ℕ :=
  (specs.map (compVarCount n)).sum

/-- Helper building the conjunction of `compValidFormula` and the disjunction of
`memClosureCFormula` across `specs`. -/
def posWitnessBody (n : ℕ) (P : List QIPoly) (specs : List (List ℕ × ℕ × ℕ)) :
    lOring.BoundedFormula Empty (totalCompVars n specs) :=
  let K := totalCompVars n specs
  let validAll := (specs.foldl
    (fun (st : ℕ × lOring.BoundedFormula Empty K) s ↦
      if hst : st.1 + compVarCount n s ≤ K then
        (st.1 + compVarCount n s, st.2 ⊓ compValidFormula (k := K) n P st.1 s hst)
      else (st.1 + compVarCount n s, st.2))
    (0, ⊤)).2
  let k_z := K + 2 * n
  let z_V := varietyFormula (k := k_z) n K (by omega) P
  let z_cov := (specs.foldl
    (fun (st : ℕ × lOring.BoundedFormula Empty k_z) s ↦
      if hst : st.1 + compVarCount n s ≤ k_z then
        (st.1 + compVarCount n s, st.2 ⊔ memClosureCFormula (k := k_z) n st.1 K s hst (by omega))
      else (st.1 + compVarCount n s, st.2))
    (0, ⊥)).2
  let coverAll := iterAll (k := K) (m := 2 * n) (z_V.imp z_cov)
  validAll ⊓ coverAll

/-- First-order `RCF` sentence witnessing `ZariskiDenseIn (V ∩ 𝕊₁^n) V` via birational
hypersurface components specified by `specs : List (List ℕ × ℕ × ℕ)`. -/
def posWitnessSentence (n : ℕ) (P : List QIPoly) (specs : List (List ℕ × ℕ × ℕ)) :
    lOring.Sentence :=
  if specs.all (validCompSpecBool n) then
    iterEx0 (posWitnessBody n P specs)
  else ⊥

/-! #### Definitional Lemmas for Downstream Encoding & Semantics -/

lemma expsBox_zero (D : ℕ) : expsBox 0 D = [ [] ] := by rfl

lemma expsBox_succ (v D : ℕ) :
    expsBox (v + 1) D = (List.range (D + 1)).flatMap fun d ↦ (expsBox v D).map fun tl ↦ d :: tl :=
  by rfl

lemma expsBoxTU_def (d D m : ℕ) :
    expsBoxTU d D m = (expsBox d D).flatMap fun t ↦ (List.range (m + 1)).map fun k ↦ t ++ [k] :=
  by rfl

lemma evalCpxPolyTerm_def {k : ℕ} (v coeffOffset varOffset : ℕ)
    (exps : List (List ℕ)) (hc : coeffOffset + 2 * exps.length ≤ k)
    (hv : varOffset + 2 * v ≤ k) :
    evalCpxPolyTerm v coeffOffset varOffset exps hc hv =
      (exps.foldl
        (fun (st : ℕ × (lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k))) e ↦
          if hst : st.1 < exps.length then
            let c : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k) :=
              (rVarTerm ⟨coeffOffset + 2 * st.1, by omega⟩,
               rVarTerm ⟨coeffOffset + 2 * st.1 + 1, by omega⟩)
            let mon := monomialCpxTerm v varOffset hv e
            let cm := cpxMulTerm c mon
            (st.1 + 1, (rAddTerm st.2.1 cm.1, rAddTerm st.2.2 cm.2))
          else (st.1 + 1, st.2))
        (0, (rZeroTerm, rZeroTerm))).2 := by rfl

lemma evalLeadTerm_def {k : ℕ} (d coeffOffset varOffset m : ℕ)
    (exps : List (List ℕ)) (hc : coeffOffset + 2 * exps.length ≤ k)
    (hv : varOffset + 2 * d ≤ k) :
    evalLeadTerm d coeffOffset varOffset m exps hc hv =
      (exps.foldl
        (fun (st : ℕ × (lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k))) e ↦
          if hst : st.1 < exps.length then
            if e.getD d 0 = m then
              let c : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k) :=
                (rVarTerm ⟨coeffOffset + 2 * st.1, by omega⟩,
                 rVarTerm ⟨coeffOffset + 2 * st.1 + 1, by omega⟩)
              let mon := monomialCpxTerm d varOffset hv (e.take d)
              let cm := cpxMulTerm c mon
              (st.1 + 1, (rAddTerm st.2.1 cm.1, rAddTerm st.2.2 cm.2))
            else (st.1 + 1, st.2)
          else (st.1 + 1, st.2))
        (0, (rZeroTerm, rZeroTerm))).2 := by rfl

lemma isConstCpxPolyFormula_def {k : ℕ} (v coeffOffset : ℕ) (exps : List (List ℕ))
    (hc : coeffOffset + 2 * exps.length ≤ k) :
    isConstCpxPolyFormula v coeffOffset exps hc =
      (exps.foldl
        (fun (st : ℕ × lOring.BoundedFormula Empty k) e ↦
          if hst : st.1 < exps.length then
            if e = List.replicate v 0 then (st.1 + 1, st.2)
            else
              let cz :=
                (rVarTerm ⟨coeffOffset + 2 * st.1, by omega⟩ =' rZeroTerm) ⊓
                (rVarTerm ⟨coeffOffset + 2 * st.1 + 1, by omega⟩ =' rZeroTerm)
              (st.1 + 1, st.2 ⊓ cz)
          else (st.1 + 1, st.2))
        (0, ⊤)).2 := by rfl

lemma cpxZeroFormula_def {k : ℕ}
    (p : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) :
    cpxZeroFormula p = (p.1 =' rZeroTerm) ⊓ (p.2 =' rZeroTerm) := by rfl

lemma cpxEqFormula_def {k : ℕ}
    (p q : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) :
    cpxEqFormula p q = (p.1 =' q.1) ⊓ (p.2 =' q.2) := by rfl

lemma negWitnessSentence_def (n : ℕ) (P : List QIPoly) (exps : List (List ℕ)) :
    negWitnessSentence n P exps =
      let m := exps.length
      let k₀ := 2 * m
      let k₁ := k₀ + 2 * n
      let qTerm := evalCpxPolyTerm (k := k₁) n 0 k₀ exps (by omega) (by omega)
      let z_V := varietyFormula (k := k₁) n k₀ (by omega) P
      let z_T := unitTorusFormula (k := k₁) k₀ n (by omega)
      let van_on_torus := iterAll (k := k₀) (m := 2 * n) ((z_V ⊓ z_T).imp (cpxZeroFormula qTerm))
      let nonvan_on_V := iterEx (k := k₀) (m := 2 * n) (z_V ⊓ (cpxZeroFormula qTerm).not)
      iterEx0 (van_on_torus ⊓ nonvan_on_V) := by rfl

lemma validCompSpecBool_def (n : ℕ) (s : List ℕ × ℕ × ℕ) :
    validCompSpecBool n s =
      (s.1.Nodup && s.1.all (fun c ↦ decide (c < n)) && decide (1 ≤ s.2.2) &&
        decide (s.2.2 ≤ s.2.1)) := by rfl

lemma sumSqRatDiffTerm_def {k : ℕ} (n d zOff hOff gBaseOff tuOff : ℕ)
    (expsT expsTU : List (List ℕ))
    (hz : zOff + 2 * n ≤ k)
    (hh : hOff + 2 * expsT.length ≤ k)
    (hg : gBaseOff + 2 * n * expsTU.length ≤ k)
    (htu : tuOff + 2 * (d + 1) ≤ k) :
    sumSqRatDiffTerm n d zOff hOff gBaseOff tuOff expsT expsTU hz hh hg htu =
      ((List.range n).foldl
        (fun (acc : lOring.Term (Empty ⊕ Fin k)) j ↦
          if hj : j < n then
            let zj : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k) :=
              (rVarTerm ⟨zOff + 2 * j, by omega⟩, rVarTerm ⟨zOff + 2 * j + 1, by omega⟩)
            let hT := evalCpxPolyTerm (k := k) d hOff tuOff expsT hh (by omega)
            let gj := evalCpxPolyTerm (k := k) (d + 1) (gBaseOff + 2 * j * expsTU.length) tuOff
              expsTU (by
                have hmul : (2 * j + 2) * expsTU.length ≤ (2 * n) * expsTU.length :=
                  Nat.mul_le_mul_right _ (by omega)
                nlinarith) htu
            let hz_j := cpxMulTerm hT zj
            let diffRe := rAddTerm hz_j.1 (rNegTerm gj.1)
            let diffIm := rAddTerm hz_j.2 (rNegTerm gj.2)
            rAddTerm acc (rAddTerm (rMulTerm diffRe diffRe) (rMulTerm diffIm diffIm))
          else acc)
        rZeroTerm) := by rfl

lemma memClosureCFormula_def {k : ℕ} (n coeffOff zOff : ℕ) (s : List ℕ × ℕ × ℕ)
    (hc : coeffOff + compVarCount n s ≤ k) (hz : zOff + 2 * n ≤ k) :
    memClosureCFormula n coeffOff zOff s hc hz =
      let d := s.1.length
      let expsT := expsBox d s.2.1
      let expsTU := expsBoxTU d s.2.1 s.2.2
      let ltu := expsTU.length
      let lt := expsT.length
      let FOff := coeffOff
      let hOff := coeffOff + 2 * ltu
      let gBaseOff := hOff + 2 * lt
      let k₁ := k + 1
      let k₂ := k₁ + 2 * (d + 1)
      let epsTerm := rVarTerm (k := k₁) ⟨k, by omega⟩
      let epsPos := rLtFormula (k := k₁) rZeroTerm epsTerm
      let hc' : coeffOff + (2 * ltu + 2 * lt + 2 * n * ltu) ≤ k := by
        rw [compVarCount_def] at hc; exact hc
      let FTerm := evalCpxPolyTerm (k := k₂) (d + 1) FOff k₁ expsTU
        (by dsimp [FOff, k₂, k₁]; omega) (by dsimp [k₂]; omega)
      let hTerm := evalCpxPolyTerm (k := k₂) d hOff k₁ expsT
        (by dsimp [hOff, k₂, k₁]; omega) (by dsimp [k₂]; omega)
      let hNormSq := rAddTerm (rMulTerm hTerm.1 hTerm.1) (rMulTerm hTerm.2 hTerm.2)
      let sumSq := sumSqRatDiffTerm (k := k₂) n d zOff hOff gBaseOff k₁ expsT expsTU
        (by dsimp [k₂, k₁]; omega) (by dsimp [hOff, k₂, k₁]; omega)
        (by dsimp [gBaseOff, hOff, k₂, k₁, ltu] at hc' ⊢; omega) (by dsimp [k₂]; omega)
      let distLt := rLtFormula (k := k₂) sumSq (rMulTerm (rVarTerm ⟨k, by omega⟩) hNormSq)
      let exTU := iterEx (k := k₁) (m := 2 * (d + 1))
        ((cpxZeroFormula FTerm ⊓ (cpxZeroFormula hTerm).not) ⊓ distLt)
      iterAll (k := k) (m := 1) (epsPos.imp exTU) := by rfl

lemma sumSqCoordProjTerm_def {k : ℕ} (n d xOff zOff : ℕ) (hx : xOff + 2 * n ≤ k)
    (hz : zOff + 2 * d ≤ k) (coords : List ℕ) :
    sumSqCoordProjTerm n d xOff zOff hx hz coords =
      (coords.foldl
        (fun (st : ℕ × lOring.Term (Empty ⊕ Fin k)) c ↦
          if h : st.1 < d ∧ c < n then
            let dx := rAddTerm (rVarTerm ⟨zOff + 2 * st.1, by omega⟩)
              (rNegTerm (rVarTerm ⟨xOff + 2 * c, by omega⟩))
            let dy := rAddTerm (rVarTerm ⟨zOff + 2 * st.1 + 1, by omega⟩)
              (rNegTerm (rVarTerm ⟨xOff + 2 * c + 1, by omega⟩))
            (st.1 + 1, rAddTerm st.2 (rAddTerm (rMulTerm dx dx) (rMulTerm dy dy)))
          else (st.1 + 1, st.2))
        (0, rZeroTerm)).2 := by rfl

lemma projEqCoordProjFormula_def {k : ℕ} (n d yOff zOff : ℕ) (hy : yOff + 2 * n ≤ k)
    (hz : zOff + 2 * d ≤ k) (coords : List ℕ) :
    projEqCoordProjFormula n d yOff zOff hy hz coords =
      (coords.foldl
        (fun (st : ℕ × lOring.BoundedFormula Empty k) c ↦
          if h : st.1 < d ∧ c < n then
            let eqRe := rVarTerm ⟨yOff + 2 * c, by omega⟩ =' rVarTerm ⟨zOff + 2 * st.1, by omega⟩
            let eqIm :=
              rVarTerm ⟨yOff + 2 * c + 1, by omega⟩ =' rVarTerm ⟨zOff + 2 * st.1 + 1, by omega⟩
            (st.1 + 1, st.2 ⊓ (eqRe ⊓ eqIm))
          else (st.1 + 1, st.2))
        (0, ⊤)).2 := by rfl

lemma compValidFormula_def {k : ℕ} (n : ℕ) (P : List QIPoly) (coeffOff : ℕ)
    (s : List ℕ × ℕ × ℕ) (hc : coeffOff + compVarCount n s ≤ k) :
    compValidFormula n P coeffOff s hc =
      let d := s.1.length
      let D := s.2.1
      let m := s.2.2
      let expsT := expsBox d D
      let expsTU := expsBoxTU d D m
      let ltu := expsTU.length
      let lt := expsT.length
      let FOff := coeffOff
      let hOff := coeffOff + 2 * ltu
      let gBaseOff := hOff + 2 * lt
      let hc' : coeffOff + (2 * ltu + 2 * lt + 2 * n * ltu) ≤ k := by
        rw [compVarCount_def] at hc; exact hc
      let k_T := k + 2 * d
      let hTerm_T := evalCpxPolyTerm (k := k_T) d hOff k expsT
        (by dsimp [hOff, k_T]; omega) (by dsimp [k_T]; omega)
      let hNonzero := iterEx (k := k) (m := 2 * d) (cpxZeroFormula hTerm_T).not
      let leadTerm_T := evalLeadTerm (k := k_T) d FOff k m expsTU
        (by dsimp [FOff, k_T]; omega) (by dsimp [k_T]; omega)
      let leadNonzero := iterAll (k := k) (m := 2 * d)
        ((cpxZeroFormula hTerm_T).not.imp (cpxZeroFormula leadTerm_T).not)
      let k_AB := k + (2 * ltu + 2 * ltu)
      let k_ABTU := k_AB + 2 * (d + 1)
      let FTerm_AB := evalCpxPolyTerm (k := k_ABTU) (d + 1) FOff k_AB expsTU
        (by dsimp [FOff, k_ABTU, k_AB]; omega) (by dsimp [k_ABTU]; omega)
      let ATerm_AB := evalCpxPolyTerm (k := k_ABTU) (d + 1) k k_AB expsTU
        (by dsimp [k_ABTU, k_AB]; omega) (by dsimp [k_ABTU]; omega)
      let BTerm_AB := evalCpxPolyTerm (k := k_ABTU) (d + 1) (k + 2 * ltu) k_AB expsTU
        (by dsimp [k_ABTU, k_AB]; omega) (by dsimp [k_ABTU]; omega)
      let allTU_eq := iterAll (k := k_AB) (m := 2 * (d + 1))
        (cpxEqFormula FTerm_AB (cpxMulTerm ATerm_AB BTerm_AB))
      let isConstA := isConstCpxPolyFormula (k := k_AB) (d + 1) k expsTU (by dsimp [k_AB]; omega)
      let isConstB := isConstCpxPolyFormula (k := k_AB) (d + 1) (k + 2 * ltu) expsTU
        (by dsimp [k_AB]; omega)
      let F_irred := iterAll (k := k) (m := 2 * ltu + 2 * ltu)
        (allTU_eq.imp (isConstA ⊔ isConstB))
      let k_TU := k + 2 * (d + 1)
      let hTerm_TU := evalCpxPolyTerm (k := k_TU) d hOff k expsT
        (by dsimp [hOff, k_TU]; omega) (by dsimp [k_TU]; omega)
      let gCoordProj := (s.1.foldl
        (fun (st : ℕ × lOring.BoundedFormula Empty k) c ↦
          if hst : st.1 < d ∧ c < n then
            let gcTerm := evalCpxPolyTerm (k := k_TU) (d + 1) (gBaseOff + 2 * c * ltu) k expsTU
              (by
                have hmul : (2 * c + 2) * ltu ≤ (2 * n) * ltu :=
                  Nat.mul_le_mul_right _ (by omega)
                dsimp [gBaseOff, hOff, k_TU]; nlinarith) (by dsimp [k_TU]; omega)
            let Ti : lOring.Term (Empty ⊕ Fin k_TU) × lOring.Term (Empty ⊕ Fin k_TU) :=
              (rVarTerm ⟨k + 2 * st.1, by omega⟩, rVarTerm ⟨k + 2 * st.1 + 1, by omega⟩)
            let eqAll := iterAll (k := k) (m := 2 * (d + 1))
              (cpxEqFormula gcTerm (cpxMulTerm hTerm_TU Ti))
            (st.1 + 1, st.2 ⊓ eqAll)
          else (st.1 + 1, st.2))
        (0, ⊤)).2
      let FTerm_TU := evalCpxPolyTerm (k := k_TU) (d + 1) FOff k expsTU
        (by dsimp [FOff, k_TU]; omega) (by dsimp [k_TU]; omega)
      let k_TUZ := k_TU + 2 * n
      let hTerm_TUZ := evalCpxPolyTerm (k := k_TUZ) d hOff k expsT
        (by dsimp [hOff, k_TUZ, k_TU]; omega) (by dsimp [k_TUZ, k_TU]; omega)
      let z_in_V := varietyFormula (k := k_TUZ) n k_TU (by omega) P
      let z_eq_g := ((List.range n).foldl
        (fun (φ : lOring.BoundedFormula Empty k_TUZ) j ↦
          if hj : j < n then
            let zj : lOring.Term (Empty ⊕ Fin k_TUZ) × lOring.Term (Empty ⊕ Fin k_TUZ) :=
              (rVarTerm ⟨k_TU + 2 * j, by omega⟩, rVarTerm ⟨k_TU + 2 * j + 1, by omega⟩)
            let gj := evalCpxPolyTerm (k := k_TUZ) (d + 1) (gBaseOff + 2 * j * ltu) k expsTU
              (by
                have hmul : (2 * j + 2) * ltu ≤ (2 * n) * ltu :=
                  Nat.mul_le_mul_right _ (by omega)
                dsimp [gBaseOff, hOff, k_TUZ, k_TU]; nlinarith) (by dsimp [k_TUZ, k_TU]; omega)
            φ ⊓ cpxEqFormula (cpxMulTerm hTerm_TUZ zj) gj
          else φ)
        ⊤)
      let ex_z_in_V := iterEx (k := k_TU) (m := 2 * n) (z_in_V ⊓ z_eq_g)
      let subsetV := iterAll (k := k) (m := 2 * (d + 1))
        ((cpxZeroFormula FTerm_TU ⊓ (cpxZeroFormula hTerm_TU).not).imp ex_z_in_V)
      let k_x := k + (2 * n + 1)
      let k_xz := k_x + 2 * d
      let k_xzy := k_xz + 2 * n
      let x₀_W := memClosureCFormula (k := k_x) n coeffOff k s (by omega) (by omega)
      let x₀_T := unitTorusFormula (k := k_x) k n (by omega)
      let deltaPos := rLtFormula (k := k_x) rZeroTerm (rVarTerm ⟨k + 2 * n, by omega⟩)
      let z_T := unitTorusFormula (k := k_xz) k_x d (by omega)
      let distLt := rLtFormula (k := k_xz)
        (sumSqCoordProjTerm (k := k_xz) n d k k_x (by omega) (by omega) s.1)
        (rVarTerm ⟨k + 2 * n, by omega⟩)
      let y_W := memClosureCFormula (k := k_xzy) n coeffOff k_xz s (by omega) (by omega)
      let y_T := unitTorusFormula (k := k_xzy) k_xz n (by omega)
      let y_proj := projEqCoordProjFormula (k := k_xzy) n d k_xz k_x (by omega) (by omega) s.1
      let ex_y := iterEx (k := k_xz) (m := 2 * n) ((y_W ⊓ y_T) ⊓ y_proj)
      let all_z := iterAll (k := k_x) (m := 2 * d) ((z_T ⊓ distLt).imp ex_y)
      let localTorus := iterEx (k := k) (m := 2 * n + 1)
        (((x₀_W ⊓ x₀_T) ⊓ deltaPos) ⊓ all_z)
      ((((hNonzero ⊓ leadNonzero) ⊓ F_irred) ⊓ gCoordProj) ⊓ subsetV) ⊓ localTorus := by rfl

lemma totalCompVars_def (n : ℕ) (specs : List (List ℕ × ℕ × ℕ)) :
    totalCompVars n specs = (specs.map (compVarCount n)).sum := by rfl

lemma posWitnessBody_def (n : ℕ) (P : List QIPoly) (specs : List (List ℕ × ℕ × ℕ)) :
    posWitnessBody n P specs =
      let K := totalCompVars n specs
      let validAll := (specs.foldl
        (fun (st : ℕ × lOring.BoundedFormula Empty K) s ↦
          if hst : st.1 + compVarCount n s ≤ K then
            (st.1 + compVarCount n s, st.2 ⊓ compValidFormula (k := K) n P st.1 s hst)
          else (st.1 + compVarCount n s, st.2))
        (0, ⊤)).2
      let k_z := K + 2 * n
      let z_V := varietyFormula (k := k_z) n K (by omega) P
      let z_cov := (specs.foldl
        (fun (st : ℕ × lOring.BoundedFormula Empty k_z) s ↦
          if hst : st.1 + compVarCount n s ≤ k_z then
            (st.1 + compVarCount n s,
              st.2 ⊔ memClosureCFormula (k := k_z) n st.1 K s hst (by omega))
          else (st.1 + compVarCount n s, st.2))
        (0, ⊥)).2
      let coverAll := iterAll (k := K) (m := 2 * n) (z_V.imp z_cov)
      validAll ⊓ coverAll := by rfl

lemma posWitnessSentence_def (n : ℕ) (P : List QIPoly) (specs : List (List ℕ × ℕ × ℕ)) :
    posWitnessSentence n P specs =
      if specs.all (validCompSpecBool n) then
        iterEx0 (posWitnessBody n P specs)
      else ⊥ := by rfl

end GeneralWitnessSentences

section BoxPolynomialHelpers

/-- Multivariate monomial over `ℂ` built from a list of exponents. -/
noncomputable def mvPolyOfMonomial (v : ℕ) (exps : List ℕ) : MvPolynomial (Fin v) ℂ :=
  (exps.foldl
    (fun (st : ℕ × MvPolynomial (Fin v) ℂ) e ↦
      (st.1 + 1, st.2 * (if hj : st.1 < v then MvPolynomial.X ⟨st.1, hj⟩ ^ e else 1)))
    (0, 1)).2

lemma eval_mvPolyOfMonomial {v : ℕ} (z : Fin v → ℂ) (exps : List ℕ) :
    MvPolynomial.eval z (mvPolyOfMonomial v exps) = evalMonomial z exps := by
  have haux : ∀ (l : List ℕ) (k : ℕ) (p : MvPolynomial (Fin v) ℂ),
      MvPolynomial.eval z
        (l.foldl
          (fun (st : ℕ × MvPolynomial (Fin v) ℂ) e ↦
            (st.1 + 1, st.2 * (if hj : st.1 < v then MvPolynomial.X ⟨st.1, hj⟩ ^ e else 1)))
          (k, p)).2 =
        (l.foldl
          (fun (st : ℕ × ℂ) e ↦
            (st.1 + 1, st.2 * (if hj : st.1 < v then (z ⟨st.1, hj⟩) ^ e else 1)))
          (k, MvPolynomial.eval z p)).2 := by
    intro l
    induction l with
    | nil => intro k p; rfl
    | cons e es ih =>
      intro k p
      simp only [List.foldl_cons, ih]
      congr 2
      rw [map_mul]
      congr 1
      split_ifs with h
      · simp
      · simp
  rw [mvPolyOfMonomial, evalMonomial_def]
  simpa using haux exps 0 1

/-- Convert an exponent list to a finitely supported exponent map `Fin v →₀ ℕ`. -/
noncomputable def toFinsupp (v : ℕ) (e : List ℕ) : Fin v →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun i ↦ e.getD i.1 0) (fun _ _ ↦ Finset.mem_univ _)

lemma toFinsupp_apply (v : ℕ) (e : List ℕ) (i : Fin v) :
    toFinsupp v e i = e.getD i.1 0 := by
  simp [toFinsupp]

lemma mvPolyOfMonomial_eq_monomial {v : ℕ} (e : List ℕ) :
    mvPolyOfMonomial v e = MvPolynomial.monomial (toFinsupp v e) 1 := by
  have hfold : ∀ (l : List ℕ) (k : ℕ) (p : MvPolynomial (Fin v) ℂ),
      (l.foldl
        (fun (st : ℕ × MvPolynomial (Fin v) ℂ) x ↦
          (st.1 + 1, st.2 * (if hj : st.1 < v then MvPolynomial.X ⟨st.1, hj⟩ ^ x else 1)))
        (k, p)).2 =
        p * ∏ j : Fin l.length,
          if h : k + j.1 < v then MvPolynomial.X ⟨k + j.1, h⟩ ^ l[j.1] else 1 := by
    intro l
    induction l with
    | nil => intro k p; simp
    | cons x xs ih =>
      intro k p
      simp only [List.foldl_cons, ih]
      have hps := Fin.prod_univ_succ (fun j : Fin (xs.length + 1) ↦
        if h : k + j.1 < v then
          MvPolynomial.X (R := ℂ) (⟨k + j.1, h⟩ : Fin v) ^ (x :: xs)[j.1]
        else 1)
      change _ = p * ∏ j : Fin (xs.length + 1), _
      rw [hps, mul_assoc]
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ,
        add_zero]
      congr 2
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have heq : k + 1 + j.1 = k + (j.1 + 1) := by omega
      simp_rw [heq]
  have hm := hfold e 0 1
  rw [one_mul] at hm
  change mvPolyOfMonomial v e = _ at hm
  rw [hm]
  have hmon : MvPolynomial.monomial (toFinsupp v e) (1 : ℂ) =
      ∏ i : Fin v, MvPolynomial.X i ^ (e.getD i.1 0) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [toFinsupp_apply]
    · intro i; simp
  rw [hmon]
  by_cases he : e.length ≤ v
  · let S₁ : Finset (Fin v) :=
      Finset.univ.image (fun j : Fin e.length ↦ (⟨j.1, lt_of_lt_of_le j.2 he⟩ : Fin v))
    let S₂ : Finset (Fin v) := Finset.univ.filter fun i : Fin v ↦ e.length ≤ i.1
    have hsplit : (Finset.univ : Finset (Fin v)) = S₁ ∪ S₂ := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, S₁, S₂, Finset.mem_image, Finset.mem_filter,
        true_and, true_iff]
      by_cases hi : i.1 < e.length
      · left; exact ⟨⟨i.1, hi⟩, rfl⟩
      · right; omega
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      rintro i hi1 hi2
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hi1
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi2
      obtain ⟨j, rfl⟩ := hi1
      exact absurd j.2 (Nat.not_lt.2 hi2)
    rw [hsplit, Finset.prod_union hdisj]
    have hrest : ∏ i ∈ S₂, MvPolynomial.X (R := ℂ) i ^ e.getD i.1 0 = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none, pow_zero]
    rw [hrest, mul_one, Finset.prod_image]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hjv : j.1 < v := lt_of_lt_of_le j.2 he
      simp [hjv, List.getD_eq_getElem?_getD, j.2]
    · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val (n := v)) hab)
  · have hve : v ≤ e.length := by omega
    let S₁ : Finset (Fin e.length) :=
      Finset.univ.image (fun i : Fin v ↦ (⟨i.1, lt_of_lt_of_le i.2 hve⟩ : Fin e.length))
    let S₂ : Finset (Fin e.length) := Finset.univ.filter fun j : Fin e.length ↦ v ≤ j.1
    have hsplit : (Finset.univ : Finset (Fin e.length)) = S₁ ∪ S₂ := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, S₁, S₂, Finset.mem_image, Finset.mem_filter,
        true_and, true_iff]
      by_cases hj : j.1 < v
      · left; exact ⟨⟨j.1, hj⟩, rfl⟩
      · right; omega
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      rintro j hj1 hj2
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hj1
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj2
      obtain ⟨i, rfl⟩ := hj1
      exact absurd i.2 (Nat.not_lt.2 hj2)
    rw [hsplit, Finset.prod_union hdisj]
    have hrest : ∏ j ∈ S₂,
        (if h : 0 + j.1 < v then
          MvPolynomial.X (R := ℂ) (⟨0 + j.1, h⟩ : Fin v) ^ e[j.1] else 1) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hnv : ¬ j.1 < v := by omega
      simp only [Nat.zero_add, hnv, ↓reduceDIte]
    rw [hrest, mul_one, Finset.prod_image]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hiv : i.1 < v := i.2
      simp only [Nat.zero_add, hiv, ↓reduceDIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (lt_of_lt_of_le i.2 hve), Option.getD_some]
    · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val (n := e.length)) hab)

/-- Multivariate polynomial over `ℂ` built from a list of exponent vectors and coefficients. -/
noncomputable def mvPolyOfCoeffs (v : ℕ) (exps : List (List ℕ))
    (c : Fin exps.length → ℂ) : MvPolynomial (Fin v) ℂ :=
  ∑ j : Fin exps.length, MvPolynomial.C (c j) * mvPolyOfMonomial v exps[j.1]

lemma mvPolyOfCoeffs_def (v : ℕ) (exps : List (List ℕ)) (c : Fin exps.length → ℂ) :
    mvPolyOfCoeffs v exps c =
      ∑ j : Fin exps.length, MvPolynomial.C (c j) * mvPolyOfMonomial v exps[j.1] := by rfl

lemma expsBox_length_and_bound : ∀ (v D : ℕ) (e : List ℕ),
    e ∈ expsBox v D → e.length = v ∧ ∀ x ∈ e, x ≤ D
  | 0, _, e, he => by
    simp only [expsBox_zero, List.mem_singleton] at he
    subst he; simp
  | v + 1, D, e, he => by
    simp only [expsBox_succ, List.mem_flatMap, List.mem_range, List.mem_map] at he
    obtain ⟨d, hd, tl, htl, rfl⟩ := he
    obtain ⟨hlen, hbd⟩ := expsBox_length_and_bound v D tl htl
    refine ⟨by simp [hlen], fun x hx ↦ ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx'
    · omega
    · exact hbd x hx'

lemma expsBox_nodup : ∀ (v D : ℕ), (expsBox v D).Nodup
  | 0, _ => by simp [expsBox_zero]
  | v + 1, D => by
    rw [expsBox_succ, List.nodup_flatMap]
    refine ⟨fun d _ ↦ (expsBox_nodup v D).map (fun a b h ↦ List.cons.inj h |>.2), ?_⟩
    refine (List.nodup_iff_pairwise_ne.1 (List.nodup_range)).imp ?_
    intro d₁ d₂ hne e he₁ he₂
    simp only [List.mem_map] at he₁ he₂
    obtain ⟨t₁, _, rfl⟩ := he₁
    obtain ⟨t₂, _, hcons⟩ := he₂
    exact hne (List.cons.inj hcons).1.symm

lemma mem_expsBox_of_length : ∀ (v D : ℕ) (e : List ℕ),
    e.length = v → (∀ x ∈ e, x ≤ D) → e ∈ expsBox v D
  | 0, _, [], _, _ => by simp [expsBox_zero]
  | 0, _, _ :: _, hlen, _ => by simp at hlen
  | v + 1, D, [], hlen, _ => by simp at hlen
  | v + 1, D, d :: tl, hlen, hbd => by
    simp only [expsBox_succ, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨d, Nat.lt_succ_of_le (hbd d List.mem_cons_self), tl,
      mem_expsBox_of_length v D tl (by simpa using hlen)
        (fun x hx ↦ hbd x (List.mem_cons_of_mem d hx)), rfl⟩

lemma expsBoxTU_length_and_bound (d D m : ℕ) (e : List ℕ)
    (he : e ∈ expsBoxTU d D m) :
    e.length = d + 1 ∧ (∀ i : Fin d, e.getD i.1 0 ≤ D) ∧ e.getD d 0 ≤ m := by
  simp only [expsBoxTU_def, List.mem_flatMap, List.mem_range, List.mem_map] at he
  obtain ⟨t, ht, k, hk, rfl⟩ := he
  obtain ⟨htlen, htbd⟩ := expsBox_length_and_bound d D t ht
  refine ⟨by simp [htlen], fun i ↦ ?_, ?_⟩
  · have hi : i.1 < t.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    exact htbd t[i.1] (List.getElem_mem hi)
  · have hd : t.length = d := htlen
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [hd]; omega

lemma expsBoxTU_nodup (d D m : ℕ) : (expsBoxTU d D m).Nodup := by
  rw [expsBoxTU_def, List.nodup_flatMap]
  refine ⟨fun t _ ↦ List.nodup_range.map (fun a b h ↦ by
    have := congrArg (fun l ↦ l.getD t.length 0) h
    simpa [List.getD_eq_getElem?_getD] using this), ?_⟩
  refine (expsBox_nodup d D).imp ?_
  intro t₁ t₂ hne e he₁ he₂
  simp only [List.mem_map] at he₁ he₂
  obtain ⟨k₁, _, rfl⟩ := he₁
  obtain ⟨k₂, _, hcons⟩ := he₂
  have hlast : (t₁ ++ [k₁]).getLast (by simp) = (t₂ ++ [k₂]).getLast (by simp) := by
    simp [hcons]
  rw [List.getLast_append_singleton, List.getLast_append_singleton] at hlast
  subst hlast
  exact hne (List.append_cancel_right hcons).symm

lemma toFinsupp_inj {v : ℕ} {e₁ e₂ : List ℕ}
    (h1 : e₁.length = v) (h2 : e₂.length = v)
    (heq : toFinsupp v e₁ = toFinsupp v e₂) : e₁ = e₂ := by
  refine List.ext_getElem (h1.trans h2.symm) fun i hi1 hi2 ↦ ?_
  have h := congrFun (congrArg DFunLike.coe heq) ⟨i, h1 ▸ hi1⟩
  simpa [toFinsupp_apply, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] using h

lemma exists_mvPolyOfCoeffs_expsBox {v D : ℕ} (p : MvPolynomial (Fin v) ℂ)
    (hdeg : ∀ i : Fin v, p.degreeOf i ≤ D) :
    ∃ c : Fin (expsBox v D).length → ℂ, mvPolyOfCoeffs v (expsBox v D) c = p := by
  classical
  let c : Fin (expsBox v D).length → ℂ := fun j ↦ p.coeff (toFinsupp v (expsBox v D)[j.1])
  refine ⟨c, ?_⟩
  dsimp [mvPolyOfCoeffs]
  have hterm : ∀ j : Fin (expsBox v D).length,
      MvPolynomial.C (c j) * mvPolyOfMonomial v (expsBox v D)[j.1] =
        MvPolynomial.monomial (toFinsupp v (expsBox v D)[j.1]) (c j) := fun j ↦ by
    rw [mvPolyOfMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  simp_rw [hterm]
  let f : List ℕ → Fin v →₀ ℕ := toFinsupp v
  have hsum : (∑ j : Fin (expsBox v D).length,
      MvPolynomial.monomial (f (expsBox v D)[j.1]) (p.coeff (f (expsBox v D)[j.1]))) =
      ∑ s ∈ (expsBox v D).toFinset.image f, MvPolynomial.monomial s (p.coeff s) := by
    refine Finset.sum_bij (fun (j : Fin (expsBox v D).length) _ ↦ f (expsBox v D)[j.1])
      (fun j _ ↦ Finset.mem_image_of_mem f (List.mem_toFinset.2 (List.getElem_mem j.2)))
      (fun j₁ _ j₂ _ heq ↦ by
        ext
        exact (List.Nodup.getElem_inj_iff (expsBox_nodup v D)).1
          (toFinsupp_inj (expsBox_length_and_bound v D _ (List.getElem_mem j₁.2)).1
            (expsBox_length_and_bound v D _ (List.getElem_mem j₂.2)).1 heq))
      (fun s hs ↦ by
        rcases Finset.mem_image.1 hs with ⟨e, he, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 he)
        exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hsub : p.support ⊆ (expsBox v D).toFinset.image f := by
    intro s hs
    simp only [Finset.mem_image, List.mem_toFinset]
    let e : List ℕ := (List.finRange v).map fun i ↦ s i
    refine ⟨e, mem_expsBox_of_length v D e (by simp [e]) ?_, ?_⟩
    · intro x hx
      simp only [e, List.mem_map, List.mem_finRange] at hx
      obtain ⟨i, _, rfl⟩ := hx
      exact le_trans (MvPolynomial.le_degreeOf_of_mem_support i hs) (hdeg i)
    · ext i
      simp [f, toFinsupp_apply, e, List.getD_eq_getElem?_getD]
  calc
    (∑ j : Fin (expsBox v D).length,
        MvPolynomial.monomial (f (expsBox v D)[j.1]) (c j))
      = ∑ s ∈ (expsBox v D).toFinset.image f, MvPolynomial.monomial s (p.coeff s) := hsum
    _ = ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s) := by
        symm
        refine Finset.sum_subset hsub fun s _ hns ↦ ?_
        simp [MvPolynomial.notMem_support_iff.1 hns]
    _ = p := MvPolynomial.support_sum_monomial_coeff p

lemma exists_mvPolyOfCoeffs_expsBoxTU {d D m : ℕ} (F : MvPolynomial (Fin (d + 1)) ℂ)
    (hdegT : ∀ i : Fin d, F.degreeOf i.castSucc ≤ D)
    (hdegU : F.degreeOf (Fin.last d) ≤ m) :
    ∃ c : Fin (expsBoxTU d D m).length → ℂ, mvPolyOfCoeffs (d + 1) (expsBoxTU d D m) c = F := by
  classical
  let c : Fin (expsBoxTU d D m).length → ℂ :=
    fun j ↦ F.coeff (toFinsupp (d + 1) (expsBoxTU d D m)[j.1])
  refine ⟨c, ?_⟩
  dsimp [mvPolyOfCoeffs]
  have hterm : ∀ j : Fin (expsBoxTU d D m).length,
      MvPolynomial.C (c j) * mvPolyOfMonomial (d + 1) (expsBoxTU d D m)[j.1] =
        MvPolynomial.monomial (toFinsupp (d + 1) (expsBoxTU d D m)[j.1]) (c j) := fun j ↦ by
    rw [mvPolyOfMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  simp_rw [hterm]
  let f : List ℕ → Fin (d + 1) →₀ ℕ := toFinsupp (d + 1)
  have hsum : (∑ j : Fin (expsBoxTU d D m).length,
      MvPolynomial.monomial (f (expsBoxTU d D m)[j.1]) (F.coeff (f (expsBoxTU d D m)[j.1]))) =
      ∑ s ∈ (expsBoxTU d D m).toFinset.image f, MvPolynomial.monomial s (F.coeff s) := by
    refine Finset.sum_bij (fun (j : Fin (expsBoxTU d D m).length) _ ↦ f (expsBoxTU d D m)[j.1])
      (fun j _ ↦ Finset.mem_image_of_mem f (List.mem_toFinset.2 (List.getElem_mem j.2)))
      (fun j₁ _ j₂ _ heq ↦ by
        ext
        exact (List.Nodup.getElem_inj_iff (expsBoxTU_nodup d D m)).1
          (toFinsupp_inj (expsBoxTU_length_and_bound d D m _ (List.getElem_mem j₁.2)).1
            (expsBoxTU_length_and_bound d D m _ (List.getElem_mem j₂.2)).1 heq))
      (fun s hs ↦ by
        rcases Finset.mem_image.1 hs with ⟨e, he, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 he)
        exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hsub : F.support ⊆ (expsBoxTU d D m).toFinset.image f := by
    intro s hs
    simp only [Finset.mem_image, List.mem_toFinset]
    let t : List ℕ := (List.finRange d).map fun i ↦ s i.castSucc
    let k : ℕ := s (Fin.last d)
    refine ⟨t ++ [k], ?_, ?_⟩
    · simp only [expsBoxTU_def, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨t, mem_expsBox_of_length d D t (by simp [t]) ?_, k, ?_, rfl⟩
      · intro x hx
        simp only [t, List.mem_map, List.mem_finRange] at hx
        obtain ⟨i, _, rfl⟩ := hx
        exact le_trans (MvPolynomial.le_degreeOf_of_mem_support i.castSucc hs) (hdegT i)
      · exact Nat.lt_succ_of_le
          (le_trans (MvPolynomial.le_degreeOf_of_mem_support (Fin.last d) hs) hdegU)
    · ext j
      rw [toFinsupp_apply]
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · have htlen : t.length = d := by simp [t]
        rw [Fin.val_last, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega)]
        simp [htlen, k]
      · have hi : i.castSucc.1 < t.length := by simp [t]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
          List.getElem?_eq_getElem hi]
        simp [t]
  calc
    (∑ j : Fin (expsBoxTU d D m).length,
        MvPolynomial.monomial (f (expsBoxTU d D m)[j.1]) (c j))
      = ∑ s ∈ (expsBoxTU d D m).toFinset.image f, MvPolynomial.monomial s (F.coeff s) := hsum
    _ = ∑ s ∈ F.support, MvPolynomial.monomial s (F.coeff s) := by
        symm
        refine Finset.sum_subset hsub fun s _ hns ↦ ?_
        simp [MvPolynomial.notMem_support_iff.1 hns]
    _ = F := MvPolynomial.support_sum_monomial_coeff F

private lemma degreeOf_monomial_le {v : ℕ} (s : Fin v →₀ ℕ) (i : Fin v) (a : ℂ) :
    (MvPolynomial.monomial s a).degreeOf i ≤ s i := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [MvPolynomial.degreeOf_monomial_eq s i ha]

lemma degreeOf_mvPolyOfCoeffs_expsBoxTU {d D m : ℕ}
    (c : Fin (expsBoxTU d D m).length → ℂ) :
    let F := mvPolyOfCoeffs (d + 1) (expsBoxTU d D m) c
    (∀ i : Fin d, F.degreeOf i.castSucc ≤ D) ∧ F.degreeOf (Fin.last d) ≤ m := by
  intro F
  have hterm : ∀ j : Fin (expsBoxTU d D m).length,
      (MvPolynomial.C (c j) * mvPolyOfMonomial (d + 1) (expsBoxTU d D m)[j.1]).degreeOf
        (Fin.last d) ≤ m ∧
      ∀ i : Fin d,
        (MvPolynomial.C (c j) * mvPolyOfMonomial (d + 1) (expsBoxTU d D m)[j.1]).degreeOf
          i.castSucc ≤ D := fun j ↦ by
    rw [mvPolyOfMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
    have hbd := expsBoxTU_length_and_bound d D m (expsBoxTU d D m)[j.1] (List.getElem_mem j.2)
    refine ⟨?_, fun i ↦ ?_⟩
    · refine (degreeOf_monomial_le _ _ _).trans ?_
      rw [toFinsupp_apply]; exact hbd.2.2
    · refine (degreeOf_monomial_le _ _ _).trans ?_
      rw [toFinsupp_apply]; exact hbd.2.1 i
  refine ⟨fun i ↦ ?_, ?_⟩
  · refine (MvPolynomial.degreeOf_sum_le _ _ _).trans ?_
    exact Finset.sup_le fun j _ ↦ (hterm j).2 i
  · refine (MvPolynomial.degreeOf_sum_le _ _ _).trans ?_
    exact Finset.sup_le fun j _ ↦ (hterm j).1

lemma coeff_mvPolyOfCoeffs {v : ℕ} {exps : List (List ℕ)} (hnodup : exps.Nodup)
    (hlen : ∀ e ∈ exps, e.length = v) (c : Fin exps.length → ℂ) (j : Fin exps.length) :
    (mvPolyOfCoeffs v exps c).coeff (toFinsupp v exps[j.1]) = c j := by
  dsimp [mvPolyOfCoeffs]
  simp only [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single j]
  · rw [mvPolyOfMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    simp
  · intro b _ hbj
    rw [mvPolyOfMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    have hne : toFinsupp v exps[b.1] ≠ toFinsupp v exps[j.1] := fun heq ↦ by
      apply hbj; ext
      exact (List.Nodup.getElem_inj_iff hnodup).1
        (toFinsupp_inj (hlen _ (List.getElem_mem b.2)) (hlen _ (List.getElem_mem j.2)) heq)
    simp [hne]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma isClosed_euclidean_variety (n : ℕ) (P : List QIPoly) :
    IsClosed (varietyOfQISystem n P) := by
  have heval_cont : ∀ p : QIPoly, Continuous fun z : Fin n → ℂ ↦ evalQIPoly z p := fun p ↦ by
    have hmon_cont : ∀ e : List ℕ, Continuous fun z : Fin n → ℂ ↦ evalMonomial z e := fun e ↦ by
      have haux : ∀ (l : List ℕ) (k : ℕ) (f : (Fin n → ℂ) → ℂ), Continuous f →
          Continuous fun z : Fin n → ℂ ↦
            (l.foldl (fun st x ↦ (st.1 + 1, st.2 *
              if h : st.1 < n then (z ⟨st.1, h⟩) ^ x else 1)) (k, f z)).2 := by
        intro l
        induction l with
        | nil => intro _ _ hf; exact hf
        | cons x xs ih =>
          intro k f hf
          simp only [List.foldl_cons]
          refine ih (k + 1) _ (hf.mul ?_)
          split_ifs with h
          · exact (continuous_apply (⟨k, h⟩ : Fin n)).pow x
          · exact continuous_const
      simpa only [evalMonomial_def] using haux e 0 (fun _ ↦ 1) continuous_const
    have hfold_cont : ∀ (l : QIPoly) (f : (Fin n → ℂ) → ℂ), Continuous f →
        Continuous fun z : Fin n → ℂ ↦
          l.foldl (fun s m ↦ s + evalQICoeff m.2 * evalMonomial z m.1) (f z) := by
      intro l
      induction l with
      | nil => intro _ hf; exact hf
      | cons m ms ih =>
        intro f hf
        simp only [List.foldl_cons]
        exact ih _ (hf.add (continuous_const.mul (hmon_cont m.1)))
    simpa only [evalQIPoly_def] using hfold_cont p (fun _ ↦ 0) continuous_const
  have hvar_eq : varietyOfQISystem n P = ⋂ p ∈ P, {z : Fin n → ℂ | evalQIPoly z p = 0} := by
    ext z; simp [varietyOfQISystem_def]
  rw [hvar_eq]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ isClosed_eq (heval_cont p) continuous_const

lemma exists_nat_eq_complexDim_of_nonempty' {n : ℕ} {V : Set (Fin n → ℂ)}
    (_hV : IsAlgebraicVariety V) (hne : V.Nonempty) :
    ∃ d : ℕ, d ≤ n ∧ complexDim V = (d : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
  have _ : T1Space (Fin n → ℂ) := t1Space_affineZariski
  obtain ⟨x₀, hx₀⟩ := hne
  let C₀ : TopologicalSpace.IrreducibleCloseds {y // y ∈ V} :=
    ⟨{⟨x₀, hx₀⟩}, isIrreducible_singleton, isClosed_singleton⟩
  have hge : (0 : WithBot ℕ∞) ≤ complexDim V := by
    rw [complexDim_def, topologicalKrullDim]
    exact Order.le_krullDim_iff.2 ⟨⟨0, ![C₀], fun i ↦ i.elim0⟩, rfl⟩
  have hmono : @topologicalKrullDim {x // x ∈ V} _ ≤
      @topologicalKrullDim {x // x ∈ (Set.univ : Set (Fin n → ℂ))} _ :=
    topologicalKrullDim_subspace_mono (Set.subset_univ V)
  have huniv : @topologicalKrullDim {x // x ∈ (Set.univ : Set (Fin n → ℂ))} _ =
      (n : WithBot ℕ∞) := by
    rw [(Homeomorph.Set.univ (Fin n → ℂ)).isHomeomorph.topologicalKrullDim_eq,
      topologicalKrullDim_affineZariski_eq]
    simp
  have hle : complexDim V ≤ (n : WithBot ℕ∞) := (complexDim_def V ▸ hmono).trans_eq huniv
  have hnbot : complexDim V ≠ ⊥ := fun h ↦ by
    rw [h] at hge; exact not_le_of_gt (WithBot.bot_lt_coe 0) hge
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 hnbot
  rw [← ha] at hle
  have hatop : a ≠ ⊤ := by
    rintro rfl
    exact not_lt_of_ge hle (WithBot.coe_lt_coe.2 (ENat.natCast_lt_top n))
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1 hatop
  rw [← hd] at hle
  exact ⟨d, ENat.natCast_le_natCast.1 (WithBot.coe_le_coe.1 hle), by rw [← ha, ← hd]; rfl⟩

end BoxPolynomialHelpers

end Papers.arxiv_2409_12867

end
