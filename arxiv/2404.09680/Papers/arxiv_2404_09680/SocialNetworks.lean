module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohabat Tarkeshian, "On the geometry of
   exponential random graphs and applications", arXiv:2404.09680,
   https://arxiv.org/abs/2404.09680. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09680.StronglyRayleighGraphs

/-!
# Section 6: Real-World Social Network Applications

This module formalizes Section 6 (`\label{sub:algorithms}`, `extensions--ergms.tex`, lines
369–499) of Mohabat Tarkeshian, *On the geometry of exponential random graphs and applications*
(`arXiv:2404.09680`):

- **Medici business social network** (`\label{fig:medici}`, `svg-inkscape/medici_svg-tex.pdf`,
  16 vertices, 15 edges) with MCMC MLE parameters and **Proposition 6.1** (`\label{prop:mediciSR}`,
  `not_isStronglyRayleigh_medici`).
- **Sampson monastery social network** (`\label{fig:sampson}`, `svg-inkscape/sampson_svg-tex.pdf`,
  18 vertices, 29 edges) with MCMC MLE parameters and **Proposition 6.2** (`\label{prop:sampsonSR}`,
  `not_isStronglyRayleigh_sampson`).
- **Lazega law firm social network** (`\label{fig:lazega}`, `svg-inkscape/lazega_svg-tex.pdf`,
  36 vertices, 115 edges) with MCMC MLE parameters and **Proposition 6.3** (`\label{prop:lawfirm}`,
  `not_isStronglyRayleigh_lazega`).
- **Bank wiring friendship network** (`\label{fig:bankwiring}`,
  `svg-inkscape/bankwiring_svg-tex.pdf`, 14 vertices, 13 edges) with MCMC MLE parameters and
  **Proposition 6.4** (`\label{prop:bankwiring}`, `not_isStronglyRayleigh_bankWiring`).

Each proposition follows directly from **Proposition 4.3** (`\label{prop:neccondition1}`,
`beta_le_neg_beta2_of_isStronglyRayleigh_of_hasTriangle`) applied to an explicit triangle in the
corresponding network, matching the reasoning of Section 6 of the paper.
-/

public section

namespace Papers.arxiv_2404_09680

/-! ### 1. Medici Business Social Network (`\label{fig:medici}`, Proposition 6.1) -/

/-- Edge list of the 16-family Medici business social network extracted from
`svg-inkscape/medici_svg-tex.pdf` (`\label{fig:medici}`, `extensions--ergms.tex`, lines 380–390). -/
def mediciEdges : Finset (Sym2 (Fin 16)) :=
  ([ (0, 1), (0, 2), (0, 3), (0, 4), (1, 4), (1, 7), (2, 3), (3, 8), (3, 9), (3, 10),
     (4, 5), (4, 7), (5, 6), (5, 7), (6, 7) ] : List (Fin 16 × Fin 16)).map
    (fun p ↦ s(p.1, p.2)) |>.toFinset

/-- The Medici business social network graph on `Fin 16`. -/
def mediciGraph : SimpleGraph (Fin 16) :=
  SimpleGraph.fromEdgeSet (mediciEdges : Set (Sym2 (Fin 16)))

instance instDecidableRelMediciGraphAdj : DecidableRel mediciGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) ∈ mediciEdges ∧ u ≠ v))

/-- MCMC maximum likelihood parameter estimates for the Medici business social network
(`extensions--ergms.tex`, lines 394–399):
`β_1 = -4.2858`, `β_2 = 1.0611`, `β_3 = -0.6339`, `β = 1.3126`. -/
def mediciParams (T : ℝ) (hT : 0 < T) : MarkovGraphParams where
  T := T
  hT := hT
  β := 1.3126
  βStar
    | 1 => -4.2858
    | 2 => 1.0611
    | 3 => -0.6339
    | _ => 0

/-- **Proposition 6.1** (`\label{prop:mediciSR}`, `extensions--ergms.tex`, lines 403–405):
The Markov random graph model on the Medici business social network is not strongly Rayleigh. -/
theorem not_isStronglyRayleigh_medici (T : ℝ) (hT : 0 < T) :
    ¬ IsStronglyRayleigh (markovGraphProb mediciGraph (mediciParams T hT)) := by
  intro hSR
  have htri : HasTriangle mediciGraph :=
    (hasTriangle_iff mediciGraph).mpr ⟨0, 2, 3, by decide, by decide, by decide⟩
  have hβ := beta_le_neg_beta2_of_isStronglyRayleigh_of_hasTriangle
    mediciGraph (mediciParams T hT) htri hSR
  change (1.3126 : ℝ) ≤ -(1.0611 : ℝ) at hβ
  norm_num at hβ

/-! ### 2. Sampson Monastery Social Network (`\label{fig:sampson}`, Proposition 6.2) -/

/-- Edge list of the 18-vertex Sampson monastery social network extracted from
`svg-inkscape/sampson_svg-tex.pdf` (`\label{fig:sampson}`, `extensions--ergms.tex`,
lines 408–417). -/
def sampsonEdges : Finset (Sym2 (Fin 18)) :=
  ([ (0, 1), (0, 2), (0, 3), (0, 11), (0, 14), (1, 4), (1, 6), (1, 8), (2, 3), (2, 4),
     (3, 4), (3, 7), (3, 10), (3, 12), (3, 15), (3, 16), (4, 5), (4, 6), (4, 7), (4, 9),
     (4, 14), (4, 16), (6, 17), (7, 8), (7, 10), (7, 13), (12, 13), (12, 15), (13, 17) ] :
    List (Fin 18 × Fin 18)).map (fun p ↦ s(p.1, p.2)) |>.toFinset

/-- The Sampson monastery social network graph on `Fin 18`. -/
def sampsonGraph : SimpleGraph (Fin 18) :=
  SimpleGraph.fromEdgeSet (sampsonEdges : Set (Sym2 (Fin 18)))

instance instDecidableRelSampsonGraphAdj : DecidableRel sampsonGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) ∈ sampsonEdges ∧ u ≠ v))

/-- MCMC maximum likelihood parameter estimates for the Sampson monastery social network
(`extensions--ergms.tex`, lines 420–424): `β_1 = -0.78`, `β_2 = -0.05`, `β = 0.35`. -/
def sampsonParams (T : ℝ) (hT : 0 < T) : MarkovGraphParams where
  T := T
  hT := hT
  β := 0.35
  βStar
    | 1 => -0.78
    | 2 => -0.05
    | _ => 0

/-- **Proposition 6.2** (`\label{prop:sampsonSR}`, `extensions--ergms.tex`, lines 426–428):
The Markov random graph model on the Sampson monastery social network is not strongly Rayleigh. -/
theorem not_isStronglyRayleigh_sampson (T : ℝ) (hT : 0 < T) :
    ¬ IsStronglyRayleigh (markovGraphProb sampsonGraph (sampsonParams T hT)) := by
  intro hSR
  have htri : HasTriangle sampsonGraph :=
    (hasTriangle_iff sampsonGraph).mpr ⟨0, 2, 3, by decide, by decide, by decide⟩
  have hβ := beta_le_neg_beta2_of_isStronglyRayleigh_of_hasTriangle
    sampsonGraph (sampsonParams T hT) htri hSR
  change (0.35 : ℝ) ≤ -(-0.05 : ℝ) at hβ
  norm_num at hβ

/-! ### 3. Lazega Law Firm Social Network (`\label{fig:lazega}`, Proposition 6.3) -/

private def lazegaEdgeList : List (Fin 36 × Fin 36) :=
  [ (0, 16), (1, 6), (1, 15), (1, 16), (1, 21), (1, 25), (1, 28), (2, 17), (2, 24), (2, 27),
    (3, 11), (3, 16), (3, 18), (3, 19), (3, 21), (3, 25), (3, 27), (3, 28), (3, 30), (4, 17),
    (4, 23), (4, 27), (4, 30), (4, 31), (4, 32), (5, 23), (5, 27), (5, 29), (5, 30), (5, 31),
    (6, 17), (8, 11), (8, 15), (8, 28), (9, 23), (9, 25), (9, 28), (9, 30), (9, 33), (10, 16),
    (11, 14), (11, 15), (11, 16), (11, 18), (11, 25), (11, 28), (11, 33), (12, 30), (12, 32),
    (13, 15), (13, 16), (13, 24), (13, 27), (13, 29), (13, 31), (14, 15), (14, 18), (14, 19),
    (14, 21), (14, 23), (14, 25), (14, 28), (14, 31), (14, 34), (14, 35), (15, 16), (15, 21),
    (15, 25), (15, 26), (15, 28), (15, 31), (15, 33), (15, 35), (16, 18), (16, 21), (16, 23),
    (16, 24), (16, 25), (16, 27), (16, 28), (16, 33), (17, 27), (17, 30), (17, 31), (17, 32),
    (17, 34), (18, 21), (18, 23), (18, 25), (18, 27), (18, 33), (18, 34), (19, 21), (19, 25),
    (20, 26), (21, 30), (21, 31), (23, 25), (23, 30), (23, 35), (24, 27), (24, 34), (25, 26),
    (25, 31), (27, 29), (27, 30), (27, 31), (27, 34), (28, 33), (29, 30), (30, 31), (30, 32),
    (30, 34), (31, 32), (31, 34) ]

/-- Edge list of the 36-lawyer Lazega law firm social network extracted from
`svg-inkscape/lazega_svg-tex.pdf` (`\label{fig:lazega}`, `extensions--ergms.tex`, lines 431–440). -/
def lazegaEdges : Finset (Sym2 (Fin 36)) :=
  (lazegaEdgeList.map (fun p ↦ s(p.1, p.2))).toFinset

/-- The Lazega law firm social network graph on `Fin 36`. -/
def lazegaGraph : SimpleGraph (Fin 36) :=
  SimpleGraph.fromEdgeSet (lazegaEdges : Set (Sym2 (Fin 36)))

instance instDecidableRelLazegaGraphAdj : DecidableRel lazegaGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) ∈ lazegaEdges ∧ u ≠ v))

private lemma lazegaGraph_adj_of_mem {u v : Fin 36} (hmem : (u, v) ∈ lazegaEdgeList)
    (hne : u ≠ v) : lazegaGraph.Adj u v :=
  ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(u, v), hmem, rfl⟩), hne⟩

/-- MCMC maximum likelihood parameter estimates for the Lazega law firm network
(`extensions--ergms.tex`, lines 442–446): `β_1 = -2.79`, `β_2 = -0.02`, `β = 0.48`. -/
def lazegaParams (T : ℝ) (hT : 0 < T) : MarkovGraphParams where
  T := T
  hT := hT
  β := 0.48
  βStar
    | 1 => -2.79
    | 2 => -0.02
    | _ => 0

/-- **Proposition 6.3** (`\label{prop:lawfirm}`, `extensions--ergms.tex`, lines 450–452):
The Markov random graph model on the Lazega law firm network is not strongly Rayleigh. -/
theorem not_isStronglyRayleigh_lazega (T : ℝ) (hT : 0 < T) :
    ¬ IsStronglyRayleigh (markovGraphProb lazegaGraph (lazegaParams T hT)) := by
  intro hSR
  have htri : HasTriangle lazegaGraph :=
    (hasTriangle_iff lazegaGraph).mpr
      ⟨1, 15, 16,
        lazegaGraph_adj_of_mem (by decide) (by decide),
        lazegaGraph_adj_of_mem (by decide) (by decide),
        lazegaGraph_adj_of_mem (by decide) (by decide)⟩
  have hβ := beta_le_neg_beta2_of_isStronglyRayleigh_of_hasTriangle
    lazegaGraph (lazegaParams T hT) htri hSR
  change (0.48 : ℝ) ≤ -(-0.02 : ℝ) at hβ
  norm_num at hβ

/-! ### 4. Bank Wiring Friendship Network (`\label{fig:bankwiring}`, Proposition 6.4) -/

/-- Edge list of the 14-employee bank wiring friendship network extracted from
`svg-inkscape/bankwiring_svg-tex.pdf` (`\label{fig:bankwiring}`, `extensions--ergms.tex`,
lines 455–464). -/
def bankWiringEdges : Finset (Sym2 (Fin 14)) :=
  ([ (0, 1), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6), (5, 7),
     (6, 7), (6, 8), (7, 8) ] : List (Fin 14 × Fin 14)).map
    (fun p ↦ s(p.1, p.2)) |>.toFinset

/-- The bank wiring friendship network graph on `Fin 14`. -/
def bankWiringGraph : SimpleGraph (Fin 14) :=
  SimpleGraph.fromEdgeSet (bankWiringEdges : Set (Sym2 (Fin 14)))

instance instDecidableRelBankWiringGraphAdj : DecidableRel bankWiringGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) ∈ bankWiringEdges ∧ u ≠ v))

/-- MCMC maximum likelihood parameter estimates for the bank wiring friendship network
(`extensions--ergms.tex`, lines 467–471): `β_1 = -2.66`, `β_2 = -0.29`, `β = 3.19`. -/
def bankWiringParams (T : ℝ) (hT : 0 < T) : MarkovGraphParams where
  T := T
  hT := hT
  β := 3.19
  βStar
    | 1 => -2.66
    | 2 => -0.29
    | _ => 0

/-- **Proposition 6.4** (`\label{prop:bankwiring}`, `extensions--ergms.tex`, lines 475–477):
The Markov random graph model on the bank wiring friendship network is not strongly Rayleigh. -/
theorem not_isStronglyRayleigh_bankWiring (T : ℝ) (hT : 0 < T) :
    ¬ IsStronglyRayleigh (markovGraphProb bankWiringGraph (bankWiringParams T hT)) := by
  intro hSR
  have htri : HasTriangle bankWiringGraph :=
    (hasTriangle_iff bankWiringGraph).mpr ⟨1, 2, 3, by decide, by decide, by decide⟩
  have hβ := beta_le_neg_beta2_of_isStronglyRayleigh_of_hasTriangle
    bankWiringGraph (bankWiringParams T hT) htri hSR
  change (3.19 : ℝ) ≤ -(-0.29 : ℝ) at hβ
  norm_num at hβ

end Papers.arxiv_2404_09680
