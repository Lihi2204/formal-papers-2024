module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Cooley, Johannes Machata, Matija
   Pasch, "Loose Hamilton paths in the 3-uniform cube hypergraph", arXiv:2406.00401,
   https://arxiv.org/abs/2406.00401v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00401.BaseCaseChecker

/-!
# Base Case Witness Data and Kernel Verifier ($d = 4$)

This module encodes the 242 witness almost-Hamilton loose paths in $\mathcal{Q}_4^3$ used to
verify Proposition `dim4` ($\mathcal{A}(4)$) from Section 3.2 and Appendix A of *Loose Hamilton
paths in the 3-uniform cube hypergraph* (`arXiv:2406.00401`) under standard Lean axioms, without
`native_decide`.

Each witness is packed as `(start, v1, v77, v78, x, y, moves)` where vertex codes lie in `0..80`
and `moves` stores 39 consecutive 3-bit `(dir, bit)` hyperedge steps. Binary-tree chunking and
a static lookup trie allow Lean's kernel to validate all 242 paths and all 1,067 covered
normalized configurations in seconds without `set_option` overrides.

## Source correspondence

- `main.tex`:
  - Section 3.2: `witnessTree`, `witnessTree_valid`,
    `allMonotone_ok`.
  - Appendix A: kernel-checked analogs of `\allnc`, `\coveredc`, and
    `\notcoveredc`.

## Formalization Notes

None in Section 3.2 or Appendix A.
-/

public section

namespace Papers.arxiv_2406_00401

section PackedData

/-- Witness subtree `idx % 16 = 0`. -/
def wSub0 : WTree WitnessEntry :=
  (.node (.node (.node (.node (.leaf (0, 9, 4, 1, 2, 3, 107446475808814830594390874242178106))
  (.leaf (0, 3, 19, 1, 39, 78, 42814872887488718811934858835145676))) (.node (.leaf (0, 54, 28,
  1, 14, 35, 36139242298345760332149075242303017)) (.leaf (0, 9, 39, 40, 2, 78,
  139880486038226591655813235945386890)))) (.node (.node (.leaf (0, 9, 10, 1, 12, 52,
  73250169226948792417510421336402018)) (.leaf (0, 3, 14, 13, 2, 4,
  158078359249331634201650725946379316))) (.node (.leaf (0, 54, 39, 40, 14, 53,
  137032624823617304579733481484295249)) (.leaf (0, 6, 7, 4, 37, 48,
  107677294056687098978690514260536597))))) (.node (.node (.node (.leaf (0, 54, 67, 13, 2, 24,
  20093908138273207633223060539620329)) (.leaf (0, 9, 55, 1, 5, 41,
  12681273409477929516051432381102218))) (.node (.leaf (0, 6, 7, 4, 9, 40,
  109630302938738060724521581705774989)) (.leaf (0, 54, 3, 4, 11, 25,
  137344378734257844278600236002736873)))) (.node (.node (.leaf (0, 6, 37, 40, 5, 8,
  84988190159803588737332286758634437)) (.leaf (0, 3, 22, 13, 5, 42,
  63192588724434846800933128490966644))) (.node (.leaf (0, 6, 16, 13, 1, 12,
  119691913748059324040791039520939277)) (.leaf (0, 6, 43, 40, 26, 53,
  119725416072044960926929129188459845))))))

/-- Witness subtree `idx % 16 = 1`. -/
def wSub1 : WTree WitnessEntry :=
  (.node (.node (.node (.node (.leaf (0, 18, 4, 1, 3, 5, 107887664727399786565125248160233579))
  (.leaf (0, 6, 67, 13, 29, 62, 17137781036546738006371969904126597))) (.node (.leaf (0, 54, 1,
  4, 10, 30, 91150566525415027711612677585046713)) (.leaf (0, 3, 67, 40, 5, 80,
  39382053328009035917686096344321780)))) (.node (.node (.leaf (0, 3, 55, 1, 14, 51,
  16854858638837972161174167400263364)) (.leaf (0, 9, 40, 13, 2, 6,
  39387042731901200488715276917848610))) (.node (.leaf (0, 18, 7, 1, 3, 8,
  86389251195435836273432239303170291)) (.leaf (0, 54, 58, 4, 37, 53,
  18331921592529016775987020741330553))))) (.node (.node (.node (.leaf (0, 9, 7, 1, 2, 39,
  101723119863190877448880394067857010)) (.leaf (0, 18, 28, 1, 3, 44,
  40341878901580678280465569274564475))) (.node (.leaf (0, 27, 3, 4, 9, 45,
  138734799738833113707706664972597672)) (.leaf (0, 6, 4, 13, 5, 15,
  52143592772977952679708000284885709)))) (.node (.node (.leaf (0, 9, 49, 40, 4, 11,
  80649602181974728560697907679159106)) (.leaf (0, 9, 40, 13, 8, 49,
  30263647733708842223186984206248330))) (.node (.leaf (0, 27, 4, 13, 1, 14,
  54974224043566476832463272715537504)) (.leaf (0, 2, 13, 40, 4, 80,
  11274621304318963743034225595612119))))))

/-- Witness subtree `idx % 16 = 2`. -/
def wSub2 : WTree WitnessEntry :=
  (.node (.node (.node (.node (.leaf (0, 54, 4, 1, 2, 12, 113243094009418306440926102649527481)
  ) (.leaf (0, 27, 49, 40, 1, 2, 73970999286863593056389594468107640))) (.node (.leaf (0, 18,
  40, 13, 2, 41, 28843638113791223662673477178506979)) (.leaf (0, 27, 39, 40, 8, 77,
  127080583782296389328388600875064360)))) (.node (.node (.leaf (0, 54, 16, 13, 4, 29,
  104845337357540352123616877066594841)) (.leaf (0, 27, 14, 13, 4, 17,
  147489123622917191921170029471054872))) (.node (.leaf (0, 54, 22, 13, 2, 14,
  81632485685535978885056407750094361)) (.leaf (0, 9, 4, 13, 27, 40,
  60420320183348579234909887033228346))))) (.node (.node (.node (.leaf (0, 9, 7, 1, 3, 36,
  90551320230636048683377890585166274)) (.leaf (0, 3, 1, 4, 10, 35,
  92916181686480199518497471900772164))) (.node (.leaf (0, 2, 22, 4, 17, 45,
  42446856329817785275654005391014815)) (.leaf (0, 18, 28, 1, 3, 37,
  40167086150168387533986269246429363)))) (.node (.node (.leaf (0, 9, 49, 40, 5, 15,
  80651786898750146997189754315961154)) (.leaf (0, 2, 12, 13, 26, 29,
  138098711917850158789331479943740311))) (.node (.leaf (0, 6, 7, 1, 2, 41,
  84533713803498611117106338112794909)) .empty))))

/-- Witness subtree `idx % 16 = 3`. -/
def wSub3 : WTree WitnessEntry :=
  (.node (.node (.node (.node (.leaf (0, 27, 4, 1, 3, 11, 110680648910577183586118453520108440)
  ) (.leaf (0, 54, 31, 40, 1, 4, 45772719517568212201425404149733905))) (.node (.leaf (0, 27,
  4, 13, 26, 35, 60764140137747765528127660275669416)) (.leaf (0, 6, 49, 40, 8, 80,
  63447637803163968285887696909307717)))) (.node (.node (.leaf (0, 27, 16, 13, 8, 29,
  120385775826255035850389388768297296)) (.leaf (0, 18, 22, 13, 2, 25,
  63522653259033509376910156061516739))) (.node (.leaf (0, 9, 55, 1, 12, 34,
  19831593836893144226536397410548866)) (.leaf (0, 3, 14, 13, 29, 41,
  146321000133903027452526993662857044))))) (.node (.node (.node (.leaf (0, 9, 4, 1, 3, 38,
  120754366360523945856325028761640242)) (.leaf (0, 18, 10, 13, 1, 34,
  87077916999961377958519263035800099))) (.node (.leaf (0, 1, 58, 4, 36, 38,
  15141764105328083125277280164598686)) (.leaf (0, 3, 7, 1, 5, 42,
  87832165232506601114079971454721820)))) (.node (.node (.leaf (0, 9, 39, 40, 5, 25,
  132285354277203026943951471716773058)) (.leaf (0, 54, 67, 13, 26, 32,
  7380240847109975107016463781254049))) (.node (.leaf (0, 9, 19, 1, 5, 38,
  45080328155597729687670209014036586)) .empty))))

/-- Witness subtree `idx % 16 = 4`. -/
def wSub4 : WTree WitnessEntry :=
  (.node (.node (.node (.node (.leaf (0, 9, 7, 1, 3, 12, 86394331669234649469983685049139650))
  (.leaf (0, 3, 49, 40, 4, 17, 73403778561926201426458327606875764))) (.node (.leaf (0, 18, 16,
  13, 27, 44, 106317715519644041875766409649549987)) (.leaf (0, 18, 49, 40, 26, 71,
  65814467173036442800804804768444603)))) (.node (.node (.leaf (0, 9, 10, 13, 8, 31,
  91349636739251144214053665565782690)) (.leaf (0, 18, 4, 13, 5, 26,
  60712058218788712075877919385887483))) (.node (.leaf (0, 6, 13, 4, 37, 39,
  79486508469300590825688038238868357)) (.leaf (0, 54, 4, 1, 41, 80,
  122323590365483271061172793419208729))))) (.node (.node (.node (.leaf (0, 18, 58, 4, 2, 41,
  7969612663419639448304440549364395)) (.leaf (0, 6, 19, 1, 39, 40,
  43835158108429065403139896221767637))) (.node (.leaf (0, 9, 58, 4, 37, 44,
  10691052107717583681497187138570426)) (.leaf (0, 6, 13, 4, 1, 39,
  63459445299604871926125646411144981)))) (.node (.node (.leaf (0, 2, 49, 40, 8, 20,
  63660522849671682082307575265856855)) (.leaf (0, 54, 5, 4, 38, 43,
  147780827322720364160284665194673945))) (.node (.leaf (0, 6, 7, 1, 5, 39,
  85172765686161059574487685027950877)) .empty))))

/-- Witness subtree `idx % 16 = 5`. -/
def wSub5 : WTree WitnessEntry :=
  (.node (.node (.node (.node (.leaf (0, 27, 4, 1, 3, 13, 112956958559073387043749700058954208)
  ) (.leaf (0, 18, 67, 40, 5, 21, 39508512106706178402273852067391739))) (.node (.leaf (0, 3,
  13, 4, 36, 73, 64595635478879337028320500358481364)) (.leaf (0, 3, 7, 1, 5, 8,
  89962957385350749006212646995518796)))) (.node (.node (.leaf (0, 54, 12, 13, 2, 40,
  140013984054493991675208506068684025)) (.leaf (0, 3, 7, 1, 5, 36,
  91337240255594209470702463041184668))) (.node (.leaf (0, 6, 7, 1, 39, 53,
  92781483878669798519104256435933469)) (.leaf (0, 2, 31, 4, 37, 75,
  31243220320144723261550378401704343))))) (.node (.node (.node (.leaf (0, 54, 58, 4, 2, 43,
  13454067670880108069658079286461545)) (.leaf (0, 6, 22, 13, 32, 51,
  75529366994725547277039749586455829))) (.node (.leaf (0, 27, 58, 4, 36, 53,
  17128894334102237065720086231821216)) (.leaf (0, 3, 13, 4, 1, 44,
  63138764281045432187829344608015220)))) (.node (.node (.leaf (0, 27, 13, 40, 17, 26,
  19090483011446683324954731848975768)) (.leaf (0, 54, 55, 1, 39, 51,
  9334586091348070756299412582272081))) (.node (.leaf (0, 54, 55, 1, 3, 42,
  8369338685950614001143650648394329)) .empty))))

/-- Witness subtree `idx % 16 = 6`. -/
def wSub6 : WTree WitnessEntry :=
  (.node (.node (.node (.node (.leaf (0, 54, 19, 1, 3, 14, 52970610693120390318636651637249841)
  ) (.leaf (0, 6, 41, 40, 8, 26, 155173989025546434420456467153056085))) (.node (.leaf (0, 27,
  40, 13, 28, 66, 32097768182315007660838980679469104)) (.leaf (0, 54, 19, 1, 2, 14,
  61350343810158528482596916925801329)))) (.node (.node (.leaf (0, 6, 67, 13, 2, 43,
  7502009717679511886402180957768581)) (.leaf (0, 3, 4, 1, 12, 31,
  110716187047152977203116053269097748))) (.node (.leaf (0, 2, 4, 13, 27, 31,
  60413933453424735728515914978760647)) (.leaf (0, 54, 13, 4, 38, 79,
  76549014858110617465585689294113393))))) (.node (.node (.node (.leaf (0, 3, 55, 1, 12, 33,
  15793609870693385761878367407343164)) (.leaf (0, 54, 10, 1, 39, 80,
  73690031997880814859412494473669137))) (.node (.leaf (0, 1, 10, 13, 28, 32,
  86725899053536387081963151757365718)) (.leaf (0, 6, 10, 1, 14, 32,
  79810983716055762524951611651531125)))) (.node (.node (.leaf (0, 18, 39, 40, 13, 53,
  137305527228977649418111891916135627)) (.leaf (0, 9, 55, 1, 41, 53,
  12831867262268340183978019763568250))) (.node (.leaf (0, 1, 13, 4, 9, 27,
  73702050432870413555861781478971230)) .empty))))

/-- Witness subtree `idx % 16 = 7`. -/
def wSub7 : WTree WitnessEntry :=
  (.node (.node (.node (.node (.leaf (0, 9, 28, 1, 5, 12, 34337207574637849019734068777167930))
  (.leaf (0, 6, 67, 40, 2, 79, 28726290453236238269448010205325069))) (.node (.leaf (0, 18, 40,
  13, 29, 69, 33879381798906326808103246424411371)) (.leaf (0, 18, 22, 4, 8, 17,
  57982731079553600599233438656486539)))) (.node (.node (.leaf (0, 6, 28, 1, 39, 41,
  37196188447785637502148728614573389)) (.leaf (0, 3, 4, 1, 12, 32,
  110594395771913962125201119913899028))) (.node (.leaf (0, 3, 58, 4, 37, 73,
  19941760567833153054995580216401460)) (.leaf (0, 27, 67, 13, 29, 68,
  8091793553869188436366969220077112))))) (.node (.node (.node (.leaf (0, 27, 58, 4, 9, 35,
  13416492645134235032050818815831056)) (.leaf (0, 9, 22, 13, 32, 69,
  81188893880612330013713685061914810))) (.node (.leaf (0, 1, 12, 13, 32, 34,
  139608697086311851383080887998815782)) (.leaf (0, 54, 1, 4, 11, 34,
  99235466166375603062628292725939305)))) (.node (.node (.leaf (0, 3, 28, 1, 5, 11,
  26168217727574665579502321438773596)) (.leaf (0, 3, 58, 4, 37, 46,
  5717785685180331970840269893732212))) (.node (.leaf (0, 9, 1, 4, 11, 48,
  100400166128351070000024610108783138)) .empty))))

/-- Witness subtree `idx % 16 = 8`. -/
def wSub8 : WTree WitnessEntry :=
  (.node (.node (.node (.node (.leaf (0, 27, 28, 1, 3, 17, 31728590796774456454073078940725416)
  ) (.leaf (0, 54, 39, 40, 2, 80, 130250595031812740547146646874134689))) (.node (.leaf (0, 9,
  40, 13, 35, 74, 26544898624684904017426857188339938)) (.leaf (0, 54, 28, 1, 12, 13,
  32115991343813260877965285573083601)))) (.node (.node (.leaf (0, 9, 3, 4, 36, 44,
  136184840481880146263196100536279202)) (.leaf (0, 27, 58, 4, 9, 32,
  13415621534163876760793287383539216))) (.node (.leaf (0, 6, 1, 4, 36, 76,
  86503362269685444749598178779014021)) (.leaf (0, 2, 16, 13, 32, 65,
  123338751063486375789590635271997391))))) (.node (.node (.node (.leaf (0, 9, 1, 4, 11, 33,
  92753130264585083622692401254529418)) (.leaf (0, 1, 10, 13, 35, 71,
  84789477552666687904756964436357526))) (.node (.leaf (0, 27, 16, 13, 28, 44,
  112990988686565324252951190794262128)) (.leaf (0, 3, 31, 4, 10, 37,
  34377885683972894742143033330949404)))) (.node (.node (.leaf (0, 27, 22, 4, 1, 10,
  60396176103194598006126040027438768)) (.leaf (0, 54, 16, 13, 32, 38,
  111075278565917797820976381574421217))) (.node (.leaf (0, 2, 16, 13, 4, 35,
  123434256200312425815077932233409167)) .empty))))

/-- Witness subtree `idx % 16 = 9`. -/
def wSub9 : WTree WitnessEntry :=
  (.node (.node (.node (.node (.leaf (0, 6, 4, 1, 5, 15, 105804384731144618375830349974352285))
  (.leaf (0, 27, 13, 40, 26, 80, 19725680993777229980521274266373664))) (.node (.leaf (0, 54,
  13, 40, 4, 10, 19438094204674843153150051564622945)) (.leaf (0, 3, 4, 1, 14, 17,
  108411983787220376043960926736040220)))) (.node (.node (.leaf (0, 27, 40, 13, 29, 53,
  31413225813600244297150505070870840)) (.leaf (0, 6, 7, 1, 14, 41,
  88381196411433382894753029945576781))) (.node (.leaf (0, 27, 67, 13, 29, 71,
  17168760351583904539901512358401392)) (.leaf (0, 54, 41, 40, 1, 13,
  158074641528376574123670515408782881))))) (.node (.node (.node (.leaf (0, 9, 28, 1, 12, 39,
  33995574436154310747303561046174626)) (.leaf (0, 9, 13, 40, 1, 12,
  15990809318588477585834160375999018))) (.node (.leaf (0, 54, 16, 13, 35, 47,
  121111043420832014935571895473990617)) (.leaf (0, 9, 3, 4, 17, 37,
  137026643791808207932885465997150626)))) (.node (.node (.leaf (0, 3, 22, 4, 8, 11,
  57976761771348721842437522830268236)) (.leaf (0, 2, 22, 13, 27, 67,
  78711987381966796874761662774465623))) (.node (.leaf (0, 6, 14, 13, 4, 44,
  160419079047024249239785303253475981)) .empty))))

/-- Witness subtree `idx % 16 = 10`. -/
def wSub10 : WTree WitnessEntry :=
  (.node (.node (.node (.node (.leaf (0, 6, 31, 4, 1, 11, 39837434856354797717203576968921885))
  (.leaf (0, 27, 7, 1, 2, 5, 89956395239455651407895885703747672))) (.node (.leaf (0, 1, 41,
  40, 4, 14, 160397860108473599675805858447956358)) (.leaf (0, 3, 13, 4, 10, 12,
  73419121678016877705429264118821140)))) (.node (.node (.leaf (0, 27, 22, 4, 36, 72,
  60379757684458163769294576962382816)) (.leaf (0, 6, 7, 4, 10, 41,
  107716001957680174547577929560323613))) (.node (.leaf (0, 54, 13, 4, 1, 8,
  63204755757718050548695881565922417)) (.leaf (0, 2, 31, 40, 5, 22,
  60415699488103524585335993809560231))))) (.node (.node (.node (.leaf (0, 54, 7, 1, 12, 40,
  88003061859705042704152358258158129)) (.leaf (0, 27, 19, 1, 3, 4,
  52468585309560126259462048136309264))) (.node (.leaf (0, 3, 37, 40, 1, 5,
  92793625623411081333093752876931636)) (.leaf (0, 9, 58, 4, 10, 48,
  5762233627411135612086327311669674)))) (.node (.node (.leaf (0, 9, 1, 4, 11, 20,
  85363415159166078512762690410150506)) (.leaf (0, 6, 41, 40, 1, 8,
  150335818345709539976132393647879117))) (.node (.leaf (0, 54, 22, 13, 2, 51,
  81664866404053470969866131280662113)) .empty))))

/-- Witness subtree `idx % 16 = 11`. -/
def wSub11 : WTree WitnessEntry :=
  (.node (.node (.node (.node (.leaf (0, 27, 58, 4, 9, 11, 18641927648976300637048853763749144)
  ) (.leaf (0, 9, 7, 1, 3, 6, 84686059332509203570161462979946882))) (.node (.leaf (0, 6, 13,
  40, 4, 47, 18341782472715249440586221776413573)) (.leaf (0, 54, 3, 4, 10, 17,
  137355255211089461388937830513830425)))) (.node (.node (.leaf (0, 9, 3, 4, 36, 80,
  135854720859448276398982759877456642)) (.leaf (0, 27, 28, 1, 14, 53,
  30293167485726130225522686371915096))) (.node (.leaf (0, 27, 5, 4, 2, 6,
  147822981823906245601978917784264976)) (.leaf (0, 27, 67, 40, 1, 39,
  26173857168598524707096640836513656))))) (.node (.node (.node (.leaf (0, 6, 10, 1, 14, 39,
  64606195614796485060657202244231541)) (.leaf (0, 54, 28, 1, 3, 7,
  30237062232824826557762620350687905))) (.node (.leaf (0, 18, 37, 40, 5, 7,
  88423400953020018101884067660112123)) (.leaf (0, 2, 31, 4, 17, 46,
  35800389131665277908217147386848159)))) (.node (.node (.leaf (0, 54, 1, 4, 9, 22,
  90184776044513221313288149075582737)) (.leaf (0, 6, 37, 40, 4, 8,
  92410921232238135272411827166582173))) (.node (.leaf (0, 1, 10, 13, 8, 50,
  89961410692931504110757792515484038)) .empty))))

/-- Witness subtree `idx % 16 = 12`. -/
def wSub12 : WTree WitnessEntry :=
  (.node (.node (.node (.node (.leaf (0, 1, 31, 4, 11, 15, 26532070594234417295630289212044710)
  ) (.leaf (0, 54, 4, 1, 3, 9, 104533713271698665506128638499690545))) (.node (.leaf (0, 3, 37,
  40, 17, 47, 102977932887519224484732881375361996)) (.leaf (0, 1, 58, 4, 11, 16,
  12872402091528871481304332750305926)))) (.node (.node (.leaf (0, 9, 4, 13, 27, 54,
  60420916425532722476802011197628682)) (.leaf (0, 3, 4, 13, 2, 27,
  55193802041986660623315570006592772))) (.node (.leaf (0, 27, 5, 4, 2, 9,
  155176028021906309209279651221937760)) (.leaf (0, 54, 31, 40, 2, 43,
  57937554152996852480612980267703849))))) (.node (.node (.node (.leaf (0, 18, 28, 1, 12, 42,
  34633014312830581703888554177977459)) (.leaf (0, 54, 31, 4, 1, 3,
  30960716898423391291812798963741153))) (.node (.leaf (0, 9, 13, 40, 8, 17,
  7243306406625276049956660800217826)) (.leaf (0, 54, 4, 13, 5, 32,
  55198248148907252942811762308897881)))) (.node (.node (.leaf (0, 18, 4, 13, 1, 26,
  52538896667062637022379416975287019)) (.leaf (0, 3, 37, 40, 5, 17,
  89878661832667681266876762941523060))) (.node (.leaf (0, 1, 5, 4, 38, 42,
  146384108087303899240917123185609238)) .empty))))

/-- Witness subtree `idx % 16 = 13`. -/
def wSub13 : WTree WitnessEntry :=
  (.node (.node (.node (.node (.leaf (0, 3, 4, 1, 12, 24, 104850725294596937983644979922451788)
  ) (.leaf (0, 27, 7, 4, 8, 10, 107597790424438948711867512059824152))) (.node (.leaf (0, 3,
  43, 40, 8, 76, 122738058149369310982996475267445444)) (.leaf (0, 3, 19, 1, 12, 25,
  58267262296403003452320000398971076)))) (.node (.node (.leaf (0, 54, 14, 13, 28, 57,
  152740436530553403107739698725788321)) (.leaf (0, 3, 16, 13, 2, 29,
  111010998200803441630999076372204668))) (.node (.leaf (0, 6, 31, 4, 2, 15,
  26502074416338698479857797480892237)) (.leaf (0, 27, 67, 40, 4, 36,
  31419459658170275504415030046202920))))) (.node (.node (.node (.leaf (0, 9, 55, 1, 12, 43,
  17490100459943339875896337849887474)) (.leaf (0, 54, 10, 1, 3, 15,
  66094494725762694513152508602822177))) (.node (.leaf (0, 9, 43, 40, 1, 44,
  108026723178304029319294312061528170)) (.leaf (0, 54, 22, 13, 5, 38,
  63594400761242233024441450093745705)))) (.node (.node (.leaf (0, 27, 4, 1, 3, 40,
  123260247406950814184973798132627480)) (.leaf (0, 18, 49, 40, 13, 26,
  75808717185827302724085346933882483))) (.node (.leaf (0, 3, 31, 4, 44, 53,
  29054033398026811978396308793806460)) .empty))))

/-- Witness subtree `idx % 16 = 14`. -/
def wSub14 : WTree WitnessEntry :=
  (.node (.node (.node (.node (.leaf (0, 6, 55, 1, 12, 26, 15683154151296536732144303135715981)
  ) (.leaf (0, 6, 10, 1, 12, 16, 67196561258131218036252521647809213))) (.node (.leaf (0, 27,
  10, 1, 5, 14, 73363765266658800305809655486458040)) (.leaf (0, 3, 4, 1, 14, 26,
  110734328676540917014747722350298380)))) (.node (.node (.leaf (0, 6, 4, 13, 31, 62,
  45085560902408343866725629211914005)) (.leaf (0, 54, 40, 13, 2, 31,
  36848349812570085842886952450137273))) (.node (.leaf (0, 6, 7, 1, 12, 14,
  93335808360487220163570882929993925)) (.leaf (0, 18, 43, 40, 5, 42,
  122845198990707241589429842331328755))))) (.node (.node (.node (.leaf (0, 9, 31, 4, 11, 39,
  29141675156201322182975053045047530)) (.leaf (0, 9, 7, 1, 12, 15,
  101393098619726561837141895714609642))) (.node (.leaf (0, 54, 39, 40, 5, 38,
  125343562609234938749203937916984401)) (.leaf (0, 3, 10, 13, 5, 53,
  92190279553745289674693123386458500)))) (.node (.node (.leaf (0, 18, 4, 1, 3, 41,
  105611598438151068023445176865831563)) (.leaf (0, 2, 39, 40, 5, 44,
  131788072536103092202189248523383623))) (.node (.leaf (0, 1, 10, 13, 29, 44,
  99916008662246694778025950206219294)) .empty))))

/-- Witness subtree `idx % 16 = 15`. -/
def wSub15 : WTree WitnessEntry :=
  (.node (.node (.node (.node (.leaf (0, 54, 67, 13, 2, 15, 10640968697095749175593941888412241
  )) (.leaf (0, 9, 5, 4, 10, 23, 150429862451254154819099151452512946))) (.node (.leaf (0, 18,
  55, 1, 14, 44, 14124679901045613942991411290541371)) (.leaf (0, 2, 3, 4, 10, 26,
  131136956798257404308608550967037263)))) (.node (.node (.leaf (0, 27, 22, 13, 28, 80,
  73970364221194968682244635165214072)) (.leaf (0, 3, 16, 13, 4, 27,
  104856306544950174095973060170686916))) (.node (.leaf (0, 18, 4, 13, 2, 3,
  43212084417961152139028426641890923)) (.leaf (0, 1, 67, 40, 5, 46,
  31440052720288991675538966681497950))))) (.node (.node (.node (.leaf (0, 2, 22, 4, 9, 44,
  52489150467134922235955348431875847)) (.leaf (0, 3, 10, 1, 12, 17,
  75956529754257419121376619332826652))) (.node (.leaf (0, 18, 41, 40, 4, 44,
  160379251281090772133518381936061603)) (.leaf (0, 9, 3, 4, 36, 49,
  138408497401409384324725624666538210)))) (.node (.node (.leaf (0, 54, 7, 4, 8, 44,
  110959405680568230211661166759282225)) (.leaf (0, 3, 39, 40, 5, 45,
  139957547137973477689252576923274508))) (.node (.leaf (0, 27, 10, 13, 28, 53,
  99940559743191098843100529150270488)) .empty))))

/-- Complete binary tree of all 242 packed witness entries. -/
def witnessTree : WTree WitnessEntry :=
  .node
    (.node (.node (.node wSub0 wSub8) (.node wSub4 wSub12))
           (.node (.node wSub2 wSub10) (.node wSub6 wSub14)))
    (.node (.node (.node wSub1 wSub9) (.node wSub5 wSub13))
           (.node (.node wSub3 wSub11) (.node wSub7 wSub15)))

/-- Static depth-16 witness-index trie for normalized $d = 4$ configurations. -/
def witnessHintTrie : HintTrie :=
  (.node (.node (.node (.node .empty (.node (.node (.node (.node .empty (.node (.node (.node
  .empty (.node (.node .empty (.node (.node (.node (.leaf 37) .empty) .empty) .empty)) .empty))
  (.node .empty (.node (.node (.node .empty (.node .empty (.node (.leaf 237) .empty))) (.node (
  .node (.node (.leaf 70) .empty) .empty) .empty)) .empty))) (.node (.node .empty (.node (.node
  .empty (.node (.node (.node (.leaf 175) .empty) .empty) .empty)) .empty)) (.node (.node (
  .node .empty (.node (.node (.node (.leaf 80) .empty) .empty) .empty)) .empty) (.node (.node
  .empty (.node (.node (.node (.leaf 19) .empty) .empty) .empty)) .empty))))) (.node (.node (
  .node (.node .empty (.node (.node .empty (.node (.node (.node (.leaf 32) .empty) .empty)
  .empty)) .empty)) .empty) (.node (.node (.node (.node (.node (.node (.node (.leaf 59) .empty)
  .empty) .empty) (.node (.node (.node (.leaf 32) .empty) .empty) .empty)) .empty) .empty) (
  .node (.node (.node .empty (.node (.node (.node (.leaf 29) .empty) .empty) .empty)) .empty)
  .empty))) .empty)) (.node (.node (.node .empty (.node (.node (.node (.node .empty (.node (
  .node (.node (.leaf 65) .empty) .empty) .empty)) .empty) .empty) .empty)) .empty) (.node (
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 156) .empty) .empty) .empty)
  .empty) .empty) (.node (.node (.node (.node (.node (.leaf 112) .empty) (.node (.leaf 229)
  .empty)) .empty) (.node (.node (.node (.leaf 218) .empty) .empty) (.node (.node (.leaf 224)
  .empty) .empty))) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 65) .empty
  ) .empty) .empty)) .empty) (.node (.node (.node (.node (.node (.leaf 112) .empty) (.node (
  .leaf 70) .empty)) (.node .empty (.node (.leaf 235) .empty))) (.node (.node (.node (.leaf 70)
  .empty) (.node (.leaf 153) .empty)) (.node (.node (.leaf 94) .empty) .empty))) .empty))) (
  .node (.node (.node (.node (.node (.node (.node (.leaf 153) .empty) .empty) .empty) (.node (
  .node (.node (.leaf 212) .empty) .empty) .empty)) .empty) (.node (.node (.node (.node (.node
  (.leaf 73) .empty) (.node (.leaf 45) .empty)) .empty) (.node (.node (.node (.leaf 61) .empty)
  (.node (.leaf 73) .empty)) (.node (.node (.leaf 100) .empty) .empty))) .empty)) (.node (.node
  (.node (.node (.node (.node (.leaf 202) .empty) .empty) .empty) (.node (.node (.node (.leaf
  61) .empty) .empty) (.node (.node (.leaf 100) .empty) .empty))) .empty) .empty))) .empty))) (
  .node (.node .empty (.node (.node (.node (.node .empty (.node (.node .empty (.node (.node (
  .node (.leaf 59) .empty) .empty) .empty)) .empty)) .empty) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 5) .empty) .empty) .empty) (.node (.node (.node (.leaf 61) .empty)
  .empty) .empty)) .empty) (.node (.node .empty (.node (.node (.node (.leaf 5) .empty) .empty)
  .empty)) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 5) .empty) .empty)
  .empty)) .empty) .empty))) .empty)) (.node (.node (.node .empty (.node (.node (.node (.node (
  .node (.node (.node (.leaf 5) .empty) .empty) .empty) (.node (.node (.node (.leaf 61) .empty)
  .empty) .empty)) .empty) .empty) (.node (.node (.node .empty (.node (.node (.node (.leaf 26)
  .empty) .empty) .empty)) .empty) .empty))) .empty) (.node (.node (.node (.node .empty (.node
  (.node .empty (.node (.node (.node (.leaf 32) .empty) .empty) .empty)) .empty)) (.node .empty
  (.node (.node (.node (.node (.node (.leaf 112) .empty) (.node (.leaf 54) .empty)) (.node
  .empty (.node (.leaf 70) .empty))) (.node (.node (.node (.leaf 121) .empty) (.node (.leaf 45)
  .empty)) (.node (.node (.leaf 94) .empty) .empty))) .empty))) (.node (.node (.node (.node (
  .node (.node (.node (.leaf 3) .empty) .empty) .empty) (.node (.node (.node (.leaf 19) .empty)
  .empty) .empty)) .empty) (.node (.node .empty (.node (.node (.node (.leaf 113) .empty) .empty
  ) .empty)) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 170) .empty)
  .empty) .empty)) .empty) (.node (.node (.node .empty (.node .empty (.node (.leaf 54) .empty))
  ) (.node (.node (.node (.leaf 121) .empty) .empty) .empty)) .empty)))) .empty))))) (.node
  .empty (.node (.node (.node (.node .empty (.node (.node (.node (.node .empty (.node .empty (
  .node (.node (.node (.leaf 93) .empty) .empty) .empty))) (.node (.node .empty (.node (.node (
  .node (.leaf 119) .empty) .empty) .empty)) .empty)) (.node .empty (.node (.node (.node .empty
  (.node .empty (.node (.leaf 70) .empty))) (.node (.node (.node (.leaf 65) .empty) .empty)
  .empty)) .empty))) (.node (.node (.node (.node (.node (.node (.node (.leaf 2) .empty) .empty)
  .empty) (.node (.node (.node (.leaf 24) .empty) .empty) .empty)) .empty) (.node (.node .empty
  (.node (.node (.node (.leaf 2) .empty) .empty) .empty)) .empty)) (.node (.node (.node .empty
  (.node (.node (.node (.leaf 30) .empty) .empty) .empty)) .empty) (.node (.node (.node .empty
  (.node .empty (.node (.leaf 239) .empty))) (.node (.node (.node (.leaf 176) .empty) .empty)
  .empty)) .empty))))) (.node (.node (.node (.node .empty (.node (.node .empty (.node (.node (
  .node (.leaf 33) .empty) .empty) .empty)) .empty)) .empty) (.node (.node (.node (.node (.node
  (.node (.node (.leaf 9) .empty) .empty) .empty) (.node (.node (.node (.leaf 119) .empty)
  .empty) .empty)) .empty) .empty) (.node (.node (.node .empty (.node (.node (.node (.leaf 36)
  .empty) .empty) .empty)) .empty) .empty))) (.node (.node (.node (.node .empty (.node .empty (
  .node (.node (.node (.leaf 23) .empty) .empty) .empty))) (.node (.node .empty (.node (.node (
  .node (.leaf 82) .empty) .empty) .empty)) (.node .empty (.node (.node (.node (.leaf 23)
  .empty) .empty) (.node .empty (.node (.leaf 135) .empty)))))) (.node (.node .empty (.node (
  .node .empty (.node .empty (.node (.leaf 95) .empty))) (.node (.node (.node (.leaf 23) .empty
  ) .empty) (.node .empty (.node (.leaf 135) .empty))))) (.node (.node (.node (.node .empty (
  .node (.leaf 177) .empty)) .empty) (.node (.node (.node (.leaf 168) .empty) (.node (.leaf 34)
  .empty)) (.node (.node (.leaf 68) .empty) .empty))) .empty))) (.node (.node (.node (.node (
  .node (.node (.node (.leaf 9) .empty) .empty) .empty) (.node (.node (.node (.leaf 165) .empty
  ) .empty) .empty)) (.node .empty (.node (.node (.node (.leaf 22) .empty) .empty) (.node
  .empty (.node (.leaf 50) .empty))))) (.node (.node .empty (.node (.node (.node (.leaf 36)
  .empty) .empty) .empty)) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 36)
  .empty) .empty) .empty)) (.node (.node .empty (.node .empty (.node (.leaf 47) .empty))) (
  .node (.node (.node (.leaf 82) .empty) .empty) .empty))) (.node (.node (.node (.node (.node (
  .leaf 163) .empty) (.node (.leaf 151) .empty)) (.node .empty (.node (.leaf 38) .empty))) (
  .node (.node (.node (.leaf 77) .empty) (.node (.leaf 34) .empty)) (.node (.node (.leaf 68)
  .empty) (.node (.leaf 77) .empty)))) .empty)))))) (.node (.node (.node .empty (.node (.node (
  .node (.node .empty (.node (.node (.node (.leaf 24) .empty) .empty) .empty)) .empty) .empty)
  .empty)) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 107) .empty) .empty)
  .empty) .empty) (.node (.node .empty (.node .empty (.node (.leaf 191) .empty))) (.node (.node
  (.node (.leaf 24) .empty) .empty) .empty))) (.node (.node (.node (.node (.node (.leaf 14)
  .empty) (.node (.leaf 33) .empty)) .empty) (.node (.node (.node (.leaf 33) .empty) .empty) (
  .node (.node (.leaf 101) .empty) .empty))) .empty)) (.node (.node (.node .empty (.node (.node
  (.node (.leaf 24) .empty) .empty) .empty)) (.node (.node (.node (.node (.leaf 16) .empty) (
  .node (.leaf 33) .empty)) (.node (.node .empty (.leaf 192)) (.node (.leaf 95) .empty))) (
  .node (.node (.node (.leaf 122) (.leaf 16)) (.node (.leaf 16) .empty)) (.node (.node (.leaf
  16) .empty) (.node (.leaf 122) .empty))))) (.node (.node (.node (.node (.node (.leaf 15)
  .empty) (.node (.leaf 71) .empty)) (.node .empty (.node (.leaf 37) .empty))) (.node (.node (
  .node (.leaf 17) .empty) (.node (.leaf 15) .empty)) (.node (.node (.leaf 15) .empty) .empty))
  ) .empty))) (.node (.node (.node (.node (.node (.node (.node (.leaf 109) .empty) .empty)
  .empty) (.node (.node (.node (.leaf 17) .empty) .empty) .empty)) (.node (.node (.node (.node
  (.leaf 161) .empty) (.node (.leaf 14) .empty)) (.node .empty (.node (.leaf 15) .empty))) (
  .node (.node (.node (.leaf 109) (.leaf 52)) (.node (.leaf 133) .empty)) (.node (.node (.leaf
  12) .empty) (.node (.leaf 50) .empty))))) (.node (.node (.node (.node (.node (.leaf 107)
  .empty) (.node (.leaf 51) .empty)) .empty) (.node (.node (.node (.leaf 120) .empty) (.node (
  .leaf 91) .empty)) (.node (.node (.leaf 87) .empty) .empty))) .empty)) (.node (.node (.node (
  .node (.node (.node (.leaf 12) .empty) .empty) .empty) (.node (.node (.node (.leaf 31) .empty
  ) .empty) (.node (.node (.leaf 124) .empty) .empty))) .empty) (.node (.node (.node (.node (
  .node (.leaf 60) .empty) (.node (.leaf 71) .empty)) (.node .empty (.node (.leaf 38) .empty)))
  (.node (.node (.node (.leaf 21) .empty) (.node (.leaf 51) .empty)) (.node (.node (.leaf 149)
  .empty) (.node (.leaf 77) .empty)))) .empty))))) (.node (.node (.node (.node .empty (.node (
  .node (.node (.node (.node (.leaf 46) .empty) (.node (.leaf 104) .empty)) .empty) (.node (
  .node (.node (.leaf 99) .empty) .empty) (.node (.node (.leaf 29) .empty) .empty))) .empty)) (
  .node (.node (.node .empty (.node (.node (.node (.leaf 65) .empty) .empty) .empty)) .empty) (
  .node (.node (.node (.node .empty (.node (.leaf 99) .empty)) .empty) (.node (.node (.node (
  .leaf 37) .empty) (.node (.leaf 174) .empty)) (.node (.node (.leaf 68) .empty) .empty)))
  .empty))) (.node (.node (.node (.node (.node (.node (.node (.leaf 9) .empty) .empty) .empty)
  (.node (.node (.node (.leaf 17) .empty) .empty) .empty)) .empty) (.node (.node (.node (.node
  (.node (.leaf 160) .empty) (.node (.leaf 46) .empty)) .empty) (.node (.node (.node (.leaf 49)
  .empty) (.node (.leaf 90) .empty)) (.node (.node (.leaf 102) .empty) .empty))) .empty)) (
  .node (.node (.node (.node (.node (.node (.leaf 7) .empty) .empty) .empty) (.node (.node (
  .node (.leaf 80) .empty) .empty) (.node (.node (.leaf 126) .empty) .empty))) .empty) .empty))
  ) .empty))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (
  .leaf 0) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node (.node (.node (.node
  (.node (.node (.node (.leaf 2) .empty) .empty) .empty) (.node (.node (.node (.leaf 17) .empty
  ) .empty) .empty)) .empty) .empty) .empty)) (.node (.node (.node (.node .empty (.node .empty
  (.node (.node (.node (.leaf 30) .empty) .empty) .empty))) (.node (.node .empty (.node (.node
  (.node (.leaf 22) .empty) .empty) .empty)) .empty)) (.node .empty (.node (.node (.node (.node
  .empty (.node (.leaf 29) .empty)) .empty) (.node (.node (.node (.leaf 18) .empty) (.node (
  .leaf 74) .empty)) (.node (.node (.leaf 7) .empty) .empty))) .empty))) (.node (.node (.node (
  .node (.node (.node (.node (.leaf 108) .empty) .empty) .empty) (.node (.node (.node (.leaf 18
  ) .empty) .empty) .empty)) (.node .empty (.node (.node (.node (.leaf 172) .empty) .empty) (
  .node .empty (.node (.leaf 42) .empty))))) (.node (.node .empty (.node (.node (.node (.leaf
  108) .empty) .empty) .empty)) .empty)) (.node (.node (.node .empty (.node (.node (.node (
  .leaf 7) .empty) .empty) .empty)) .empty) (.node (.node (.node (.node (.node (.leaf 97)
  .empty) (.node (.leaf 128) .empty)) (.node .empty (.node (.leaf 49) .empty))) (.node (.node (
  .node (.leaf 34) .empty) (.node (.leaf 234) .empty)) (.node (.node (.leaf 87) .empty) (.node
  (.leaf 34) .empty)))) .empty))))) (.node (.node (.node (.node .empty (.node (.node .empty (
  .node (.node (.node (.leaf 36) .empty) .empty) .empty)) .empty)) .empty) (.node (.node (.node
  (.node (.node (.node (.node (.leaf 0) .empty) .empty) .empty) (.node (.node (.node (.leaf 2)
  .empty) .empty) .empty)) .empty) (.node (.node .empty (.node (.node (.node (.leaf 90) .empty)
  .empty) .empty)) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 27) .empty)
  .empty) .empty)) .empty) .empty))) .empty)) (.node (.node (.node .empty (.node (.node (.node
  (.node (.node (.node (.node (.leaf 7) .empty) .empty) .empty) (.node (.node (.node (.leaf 116
  ) .empty) .empty) .empty)) .empty) .empty) (.node (.node (.node .empty (.node (.node (.node (
  .leaf 27) .empty) .empty) .empty)) .empty) .empty))) (.node (.node (.node (.node .empty (
  .node .empty (.node (.node (.node (.leaf 38) .empty) .empty) .empty))) (.node (.node .empty (
  .node (.node (.node (.leaf 219) .empty) .empty) .empty)) .empty)) (.node (.node .empty (.node
  (.node .empty (.node .empty (.node (.leaf 71) .empty))) (.node (.node (.node (.leaf 82)
  .empty) .empty) (.node .empty (.node (.leaf 71) .empty))))) (.node (.node (.node (.node (
  .node (.leaf 60) .empty) (.node (.leaf 47) .empty)) (.node .empty (.node (.leaf 93) .empty)))
  (.node (.node (.node (.leaf 38) .empty) (.node (.leaf 49) .empty)) (.node (.node (.leaf 88)
  .empty) .empty))) .empty))) (.node (.node (.node (.node (.node (.node (.node (.leaf 141)
  .empty) .empty) .empty) (.node (.node (.node (.leaf 211) .empty) .empty) .empty)) (.node (
  .node .empty (.node .empty (.node (.leaf 88) .empty))) (.node (.node (.node (.leaf 141)
  .empty) .empty) .empty))) (.node (.node .empty (.node (.node (.node (.leaf 141) .empty)
  .empty) .empty)) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 217) .empty
  ) .empty) .empty)) (.node (.node .empty (.node .empty (.node (.leaf 75) .empty))) (.node (
  .node (.node (.leaf 82) .empty) .empty) .empty))) (.node (.node (.node .empty (.node .empty (
  .node (.leaf 38) .empty))) (.node (.node (.node (.leaf 82) .empty) .empty) (.node .empty (
  .node (.leaf 135) .empty)))) .empty))))) (.node (.node (.node (.node (.node (.node (.node (
  .node (.node (.leaf 97) .empty) .empty) .empty) .empty) .empty) (.node (.node (.node (.node (
  .node (.leaf 208) .empty) (.node (.leaf 230) .empty)) .empty) (.node (.node (.node (.leaf 21)
  .empty) .empty) (.node (.node (.leaf 101) .empty) .empty))) .empty)) (.node (.node (.node
  .empty (.node (.node (.node (.leaf 215) .empty) .empty) .empty)) .empty) (.node (.node (.node
  (.node (.node (.leaf 143) .empty) (.node (.leaf 185) .empty)) (.node .empty (.node (.leaf 236
  ) .empty))) (.node (.node (.node (.leaf 38) .empty) (.node (.leaf 49) .empty)) (.node (.node
  (.leaf 68) .empty) .empty))) .empty))) (.node (.node (.node (.node (.node (.node (.node (
  .leaf 9) .empty) .empty) .empty) (.node (.node (.node (.leaf 21) .empty) .empty) .empty))
  .empty) (.node (.node (.node (.node (.node (.leaf 97) .empty) (.node (.leaf 128) .empty))
  .empty) (.node (.node (.node (.leaf 50) .empty) (.node (.leaf 42) .empty)) (.node (.node (
  .leaf 87) .empty) .empty))) .empty)) (.node (.node (.node (.node (.node (.node (.leaf 204)
  .empty) .empty) .empty) (.node (.node (.node (.leaf 123) .empty) .empty) (.node (.node (.leaf
  180) .empty) .empty))) .empty) (.node (.node (.node (.node (.node (.leaf 163) .empty) (.node
  (.leaf 151) .empty)) (.node .empty (.node (.leaf 38) .empty))) (.node (.node (.node (.leaf 21
  ) .empty) (.node (.leaf 50) .empty)) (.node (.node (.leaf 68) .empty) (.node (.leaf 135)
  .empty)))) .empty)))) .empty)))))) (.node (.node .empty (.node (.node (.node (.node .empty (
  .node (.node (.node .empty (.node (.node .empty (.node (.node (.node (.leaf 32) .empty)
  .empty) .empty)) .empty)) (.node .empty (.node (.node (.node (.node (.node (.leaf 112) .empty
  ) (.node (.leaf 54) .empty)) (.node .empty (.node (.leaf 70) .empty))) (.node (.node (.node (
  .leaf 121) .empty) (.node (.leaf 49) .empty)) (.node (.node (.leaf 94) .empty) .empty)))
  .empty))) (.node (.node .empty (.node (.node .empty (.node (.node (.node (.leaf 34) .empty)
  .empty) .empty)) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 80) .empty)
  .empty) .empty)) .empty) (.node (.node (.node .empty (.node .empty (.node (.leaf 75) .empty))
  ) (.node (.node (.node (.leaf 75) .empty) .empty) .empty)) .empty))))) (.node (.node (.node (
  .node (.node (.node (.node (.node (.node (.leaf 97) .empty) .empty) .empty) .empty) .empty) (
  .node (.node (.node (.node (.node (.leaf 14) .empty) (.node (.leaf 150) .empty)) .empty) (
  .node (.node (.node (.leaf 43) .empty) .empty) (.node (.node (.leaf 101) .empty) .empty)))
  .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 146) .empty) .empty) .empty)
  ) .empty) .empty)) (.node (.node (.node (.node (.node (.node (.node (.leaf 8) .empty) .empty)
  .empty) (.node (.node (.node (.leaf 145) .empty) .empty) .empty)) .empty) .empty) (.node (
  .node (.node (.node (.node (.node (.leaf 12) .empty) .empty) .empty) (.node (.node (.node (
  .leaf 8) .empty) .empty) (.node (.node (.leaf 124) .empty) .empty))) .empty) .empty))) .empty
  )) (.node (.node (.node .empty (.node (.node (.node (.node (.node (.node (.node (.leaf 3)
  .empty) .empty) .empty) (.node (.node (.node (.leaf 19) .empty) .empty) .empty)) .empty)
  .empty) .empty)) (.node (.node (.node (.node .empty (.node (.node .empty (.node .empty (.node
  (.leaf 54) .empty))) .empty)) (.node (.node (.node (.node (.node (.leaf 46) .empty) (.node (
  .leaf 43) .empty)) .empty) (.node (.node (.node (.leaf 43) .empty) .empty) (.node (.node (
  .leaf 85) .empty) .empty))) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf
  23) .empty) .empty) .empty)) (.node (.node (.node .empty (.node (.leaf 43) .empty)) (.node
  .empty (.node (.leaf 54) .empty))) (.node (.node .empty (.node (.leaf 189) .empty)) (.node (
  .node (.leaf 136) .empty) (.node (.leaf 47) .empty))))) (.node (.node (.node (.node (.node (
  .leaf 162) .empty) (.node (.leaf 54) .empty)) (.node .empty (.node (.leaf 95) .empty))) (
  .node (.node (.node (.leaf 121) .empty) (.node (.leaf 132) .empty)) (.node (.node (.leaf 96)
  .empty) .empty))) .empty))) (.node (.node (.node .empty (.node (.node (.node .empty (.node (
  .leaf 85) .empty)) (.node .empty (.node (.leaf 45) .empty))) (.node (.node .empty (.node (
  .leaf 133) .empty)) (.node (.node (.leaf 40) .empty) (.node (.leaf 127) .empty))))) (.node (
  .node (.node (.node (.node (.leaf 159) .empty) (.node (.leaf 46) .empty)) .empty) (.node (
  .node (.node (.leaf 120) .empty) (.node (.leaf 187) .empty)) (.node (.node (.leaf 6) .empty)
  .empty))) .empty)) (.node (.node (.node (.node (.node (.node (.leaf 6) .empty) .empty) .empty
  ) (.node (.node (.node (.leaf 31) .empty) .empty) (.node (.node (.leaf 40) .empty) .empty)))
  .empty) (.node (.node (.node (.node (.node (.leaf 60) .empty) (.node (.leaf 47) .empty)) (
  .node .empty (.node (.leaf 75) .empty))) (.node (.node (.node (.leaf 75) .empty) (.node (
  .leaf 132) .empty)) (.node (.node (.leaf 127) .empty) (.node (.leaf 241) .empty)))) .empty)))
  )) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) .empty) .empty)
  .empty) .empty) .empty) (.node (.node (.node (.node (.node (.leaf 143) .empty) (.node (.leaf
  104) .empty)) .empty) (.node (.node (.node (.leaf 32) .empty) .empty) (.node (.node (.leaf 69
  ) .empty) .empty))) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 19)
  .empty) .empty) .empty)) .empty) (.node (.node (.node (.node (.node (.leaf 113) .empty) (
  .node (.leaf 37) .empty)) (.node .empty (.node (.leaf 93) .empty))) (.node (.node (.node (
  .leaf 19) .empty) (.node (.leaf 88) .empty)) (.node (.node (.leaf 30) .empty) .empty)))
  .empty))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3) .empty) .empty) .empty)
  (.node (.node (.node (.leaf 19) .empty) .empty) .empty)) .empty) (.node (.node (.node (.node
  (.node (.leaf 0) .empty) (.node (.leaf 69) .empty)) .empty) (.node (.node (.node (.leaf 3)
  .empty) (.node (.leaf 90) .empty)) (.node (.node (.leaf 86) .empty) .empty))) .empty)) (.node
  (.node (.node (.node (.node (.node (.leaf 142) .empty) .empty) .empty) (.node (.node (.node (
  .leaf 170) .empty) .empty) (.node (.node (.leaf 26) .empty) .empty))) .empty) .empty)))
  .empty))) (.node (.node (.node .empty (.node (.node (.node (.node .empty (.node (.node .empty
  (.node .empty (.node (.leaf 45) .empty))) .empty)) (.node (.node (.node (.node (.node (.leaf
  13) .empty) (.node (.leaf 14) .empty)) .empty) (.node (.node (.node (.leaf 8) .empty) .empty)
  (.node (.node (.leaf 12) .empty) .empty))) .empty)) (.node (.node (.node .empty (.node (.node
  (.node (.leaf 22) .empty) .empty) .empty)) .empty) (.node (.node (.node (.node (.node (.leaf
  111) .empty) (.node (.leaf 45) .empty)) (.node .empty (.node (.leaf 30) .empty))) (.node (
  .node (.node (.leaf 113) .empty) (.node (.leaf 74) .empty)) (.node (.node (.leaf 100) .empty)
  .empty))) .empty))) (.node (.node (.node .empty (.node (.node (.node .empty (.node (.leaf 42)
  .empty)) (.node .empty (.node (.leaf 52) .empty))) (.node (.node .empty (.node (.leaf 134)
  .empty)) (.node (.node (.leaf 11) .empty) (.node (.leaf 186) .empty))))) (.node (.node (.node
  (.node (.node (.leaf 56) .empty) (.node (.leaf 103) .empty)) .empty) (.node (.node (.node (
  .leaf 147) .empty) (.node (.leaf 56) .empty)) (.node (.node (.leaf 11) .empty) .empty)))
  .empty)) (.node (.node (.node (.node (.node (.node (.leaf 11) .empty) .empty) .empty) (.node
  (.node (.node (.leaf 40) .empty) .empty) (.node (.node (.leaf 83) .empty) .empty))) .empty) (
  .node (.node (.node (.node (.node (.leaf 106) .empty) (.node (.leaf 51) .empty)) (.node
  .empty (.node (.leaf 49) .empty))) (.node (.node (.node (.leaf 62) .empty) (.node (.leaf 106)
  .empty)) (.node (.node (.leaf 84) .empty) (.node (.leaf 132) .empty)))) .empty))))) (.node (
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf 1) .empty) .empty) .empty)
  .empty) .empty) (.node (.node (.node (.node (.node (.leaf 13) .empty) (.node (.leaf 51)
  .empty)) .empty) (.node (.node (.node (.leaf 8) .empty) .empty) (.node (.node (.leaf 87)
  .empty) .empty))) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 3) .empty)
  .empty) .empty)) .empty) .empty)) (.node (.node (.node (.node (.node (.node (.node (.leaf 10)
  .empty) .empty) .empty) (.node (.node (.node (.leaf 62) .empty) .empty) .empty)) .empty) (
  .node (.node (.node (.node (.node (.leaf 1) .empty) (.node (.leaf 42) .empty)) .empty) (.node
  (.node (.node (.leaf 10) .empty) (.node (.leaf 130) .empty)) (.node (.node (.leaf 130) .empty
  ) .empty))) .empty)) (.node (.node (.node (.node (.node (.node (.leaf 1) .empty) .empty)
  .empty) (.node (.node (.node (.leaf 6) .empty) .empty) (.node (.node (.leaf 39) .empty)
  .empty))) .empty) .empty))) .empty)) (.node (.node (.node (.node (.node (.node (.node (.node
  (.node (.node (.leaf 1) .empty) .empty) .empty) .empty) .empty) .empty) (.node (.node (.node
  .empty (.node (.node (.node (.leaf 167) .empty) .empty) .empty)) .empty) .empty)) (.node (
  .node (.node (.node (.node (.node (.node (.leaf 6) .empty) .empty) .empty) (.node (.node (
  .node (.leaf 62) .empty) .empty) .empty)) .empty) .empty) (.node (.node (.node (.node (.node
  (.node (.leaf 110) .empty) .empty) .empty) (.node (.node (.node (.leaf 40) .empty) .empty) (
  .node (.node (.leaf 39) .empty) .empty))) .empty) .empty))) .empty) (.node (.node (.node (
  .node (.node (.node (.node (.node (.node (.leaf 106) .empty) .empty) .empty) .empty) .empty)
  (.node (.node (.node (.node (.node (.leaf 207) .empty) (.node (.leaf 150) .empty)) .empty) (
  .node (.node (.node (.leaf 145) .empty) .empty) (.node (.node (.leaf 225) .empty) .empty)))
  .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 146) .empty) .empty) .empty)
  ) .empty) (.node (.node (.node (.node (.node (.leaf 60) .empty) (.node (.leaf 47) .empty)) (
  .node .empty (.node (.leaf 93) .empty))) (.node (.node (.node (.leaf 75) .empty) (.node (
  .leaf 88) .empty)) (.node (.node (.leaf 88) .empty) .empty))) .empty))) (.node (.node (.node
  (.node (.node (.node (.node (.leaf 60) .empty) .empty) .empty) (.node (.node (.node (.leaf
  213) .empty) .empty) .empty)) .empty) (.node (.node (.node (.node (.node (.leaf 106) .empty)
  (.node (.leaf 51) .empty)) .empty) (.node (.node (.node (.leaf 62) .empty) (.node (.leaf 186)
  .empty)) (.node (.node (.leaf 84) .empty) .empty))) .empty)) (.node (.node (.node (.node (
  .node (.node (.leaf 203) .empty) .empty) .empty) (.node (.node (.node (.leaf 62) .empty)
  .empty) (.node (.node (.leaf 84) .empty) .empty))) .empty) (.node (.node (.node (.node (.node
  (.leaf 60) .empty) (.node (.leaf 47) .empty)) (.node .empty (.node (.leaf 47) .empty))) (
  .node (.node (.node (.leaf 75) .empty) (.node (.leaf 127) .empty)) (.node (.node (.leaf 127)
  .empty) (.node (.leaf 47) .empty)))) .empty)))) .empty))))) (.node (.node (.node (.node
  .empty (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 155) .empty)
  .empty) .empty) .empty) .empty) (.node (.node (.node (.node (.node (.leaf 205) .empty) .empty
  ) .empty) (.node (.node (.node (.leaf 32) .empty) .empty) (.node (.node (.leaf 69) .empty)
  .empty))) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 99) .empty) .empty
  ) .empty)) .empty) .empty)) (.node (.node (.node (.node (.node (.node (.node (.leaf 59)
  .empty) .empty) .empty) (.node (.node (.node (.leaf 32) .empty) .empty) .empty)) .empty)
  .empty) (.node (.node (.node (.node (.node (.node (.leaf 142) .empty) .empty) .empty) (.node
  (.node (.node (.leaf 29) .empty) .empty) (.node (.node (.leaf 152) .empty) .empty))) .empty)
  .empty))) .empty)) (.node (.node (.node .empty (.node (.node (.node (.node (.node (.node (
  .node (.leaf 166) .empty) .empty) .empty) (.node (.node (.node (.leaf 65) .empty) .empty)
  .empty)) .empty) .empty) .empty)) .empty) (.node (.node (.node (.node .empty (.node (.node (
  .node (.node (.node (.leaf 59) .empty) (.node (.leaf 104) .empty)) .empty) (.node (.node (
  .node (.leaf 37) .empty) .empty) (.node (.node (.leaf 223) .empty) .empty))) .empty)) (.node
  (.node (.node .empty (.node (.node (.node (.leaf 210) .empty) .empty) .empty)) .empty) (.node
  (.node (.node (.node .empty (.node (.leaf 185) .empty)) .empty) (.node .empty (.node (.node (
  .leaf 226) .empty) .empty))) .empty))) (.node (.node .empty (.node (.node (.node (.node
  .empty (.node (.leaf 59) .empty)) .empty) (.node .empty (.node (.node (.leaf 102) .empty)
  .empty))) .empty)) (.node (.node (.node (.node (.node (.node (.leaf 102) .empty) .empty)
  .empty) (.node (.node (.node (.leaf 80) .empty) .empty) .empty)) .empty) .empty))) .empty)))
  (.node (.node .empty (.node (.node (.node (.node .empty (.node (.node (.node (.node (.node (
  .leaf 81) .empty) (.node (.leaf 69) .empty)) .empty) (.node (.node (.node (.leaf 29) .empty)
  .empty) (.node (.node (.leaf 28) .empty) .empty))) .empty)) (.node (.node (.node .empty (
  .node (.node (.node (.leaf 18) .empty) .empty) .empty)) .empty) .empty)) (.node (.node .empty
  (.node (.node (.node (.node .empty (.node (.leaf 81) .empty)) .empty) (.node .empty (.node (
  .node (.leaf 25) .empty) .empty))) .empty)) (.node (.node (.node (.node (.node (.node (.leaf
  4) .empty) .empty) .empty) (.node (.node (.node (.leaf 86) .empty) .empty) (.node (.node (
  .leaf 25) .empty) .empty))) .empty) .empty))) .empty)) (.node (.node (.node (.node (.node (
  .node (.node (.node (.node (.node (.leaf 154) .empty) .empty) .empty) .empty) .empty) .empty)
  (.node (.node (.node .empty (.node (.node (.node (.leaf 166) .empty) .empty) .empty)) .empty)
  .empty)) (.node (.node (.node (.node (.node (.node (.node (.leaf 5) .empty) .empty) .empty) (
  .node (.node (.node (.leaf 61) .empty) .empty) .empty)) .empty) .empty) (.node (.node (.node
  (.node (.node (.node (.leaf 200) .empty) .empty) .empty) (.node (.node (.node (.leaf 26)
  .empty) .empty) (.node (.node (.leaf 148) .empty) .empty))) .empty) .empty))) .empty) .empty)
  )) .empty))) (.node (.node (.node .empty (.node (.node (.node (.node .empty (.node (.node (
  .node .empty (.node (.node .empty (.node (.node (.node (.leaf 29) .empty) .empty) .empty))
  .empty)) (.node .empty (.node (.node (.node (.node (.node (.leaf 73) .empty) (.node (.leaf 45
  ) .empty)) (.node .empty (.node (.leaf 153) .empty))) (.node (.node (.node (.leaf 61) .empty)
  (.node (.leaf 73) .empty)) (.node (.node (.leaf 100) .empty) .empty))) .empty))) (.node (
  .node .empty (.node (.node .empty (.node (.node (.node (.leaf 74) .empty) .empty) .empty))
  .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 86) .empty) .empty) .empty))
  .empty) (.node (.node (.node .empty (.node .empty (.node (.leaf 49) .empty))) (.node (.node (
  .node (.leaf 3) .empty) .empty) .empty)) .empty))))) (.node (.node (.node (.node (.node (
  .node (.node (.node (.node (.leaf 139) .empty) .empty) .empty) .empty) .empty) (.node (.node
  (.node (.node (.node (.leaf 13) .empty) (.node (.leaf 128) .empty)) .empty) (.node (.node (
  .node (.leaf 117) .empty) .empty) (.node (.node (.leaf 103) .empty) .empty))) .empty)) (.node
  (.node (.node .empty (.node (.node (.node (.leaf 22) .empty) .empty) .empty)) .empty) .empty)
  ) (.node (.node (.node (.node (.node (.node (.node (.leaf 13) .empty) .empty) .empty) (.node
  (.node (.node (.leaf 117) .empty) .empty) .empty)) .empty) .empty) (.node (.node (.node (
  .node (.node (.node (.leaf 158) .empty) .empty) .empty) (.node (.node (.node (.leaf 28)
  .empty) .empty) (.node (.node (.leaf 83) .empty) .empty))) .empty) .empty))) .empty)) (.node
  (.node (.node .empty (.node (.node (.node (.node (.node (.node (.node (.leaf 140) .empty)
  .empty) .empty) (.node (.node (.node (.leaf 18) .empty) .empty) .empty)) .empty) .empty)
  .empty)) .empty) (.node (.node (.node (.node .empty (.node (.node (.node (.node (.node (.leaf
  81) .empty) (.node (.leaf 69) .empty)) .empty) (.node (.node (.node (.leaf 59) .empty) .empty
  ) (.node (.node (.leaf 28) .empty) .empty))) .empty)) (.node (.node (.node .empty (.node (
  .node (.node (.leaf 18) .empty) .empty) .empty)) .empty) (.node (.node (.node (.node .empty (
  .node (.leaf 59) .empty)) .empty) (.node (.node (.node (.leaf 175) .empty) (.node (.leaf 74)
  .empty)) (.node (.node (.leaf 102) .empty) .empty))) .empty))) (.node (.node (.node (.node (
  .node (.node (.node (.leaf 5) .empty) .empty) .empty) (.node (.node (.node (.leaf 61) .empty)
  .empty) .empty)) .empty) (.node (.node (.node (.node (.node (.leaf 131) .empty) (.node (.leaf
  157) .empty)) .empty) (.node (.node (.node (.leaf 74) .empty) (.node (.leaf 131) .empty)) (
  .node (.node (.leaf 154) .empty) .empty))) .empty)) (.node (.node (.node (.node (.node (.node
  (.leaf 4) .empty) .empty) .empty) (.node (.node (.node (.leaf 5) .empty) .empty) (.node (
  .node (.leaf 25) .empty) .empty))) .empty) .empty))) .empty))) (.node (.node (.node .empty (
  .node (.node (.node (.node .empty (.node (.node .empty (.node .empty (.node (.leaf 73) .empty
  ))) .empty)) (.node (.node (.node (.node (.node (.leaf 44) .empty) (.node (.leaf 42) .empty))
  .empty) (.node (.node (.node (.leaf 81) .empty) .empty) (.node (.node (.leaf 44) .empty)
  .empty))) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 118) .empty)
  .empty) .empty)) .empty) (.node (.node (.node (.node .empty (.node (.leaf 81) .empty)) .empty
  ) (.node (.node (.node (.leaf 5) .empty) (.node (.leaf 131) .empty)) (.node (.node (.leaf 25)
  .empty) .empty))) .empty))) (.node (.node (.node .empty (.node (.node (.node .empty (.node (
  .leaf 44) .empty)) .empty) (.node .empty (.node .empty (.node (.leaf 130) .empty))))) (.node
  (.node (.node (.node .empty (.node (.leaf 44) .empty)) .empty) (.node (.node (.node (.leaf 56
  ) .empty) .empty) .empty)) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf
  25) .empty) .empty) .empty)) .empty) (.node (.node (.node (.node (.node (.leaf 1) .empty) (
  .node (.leaf 42) .empty)) (.node .empty (.node (.leaf 90) .empty))) (.node (.node (.node (
  .leaf 10) .empty) (.node (.leaf 56) .empty)) (.node (.node (.leaf 130) .empty) (.node (.leaf
  187) .empty)))) .empty))))) (.node (.node (.node (.node .empty (.node (.node (.node (.node (
  .node (.leaf 139) .empty) (.node (.leaf 103) .empty)) .empty) (.node (.node (.node (.leaf 157
  ) .empty) .empty) (.node (.node (.leaf 183) .empty) .empty))) .empty)) (.node (.node (.node
  .empty (.node (.node (.node (.leaf 140) .empty) .empty) .empty)) .empty) .empty)) (.node (
  .node (.node (.node (.node (.node (.node (.leaf 56) .empty) .empty) .empty) (.node (.node (
  .node (.leaf 147) .empty) .empty) .empty)) .empty) (.node (.node (.node (.node .empty (.node
  (.leaf 44) .empty)) .empty) (.node (.node (.node (.leaf 56) .empty) .empty) .empty)) .empty))
  (.node (.node (.node .empty (.node (.node (.node (.leaf 216) .empty) .empty) .empty)) .empty)
  .empty))) .empty)) (.node (.node (.node (.node .empty (.node (.node (.node .empty (.node (
  .node (.node (.leaf 118) .empty) .empty) .empty)) .empty) .empty)) (.node (.node (.node (
  .node (.node (.node (.node (.leaf 4) .empty) .empty) .empty) (.node (.node (.node (.leaf 86)
  .empty) .empty) .empty)) .empty) .empty) (.node (.node (.node .empty (.node (.node (.node (
  .leaf 25) .empty) .empty) .empty)) .empty) .empty))) .empty) (.node (.node (.node (.node (
  .node (.node (.node (.node (.node (.leaf 1) .empty) .empty) .empty) .empty) .empty) (.node (
  .node (.node (.node (.node (.leaf 13) .empty) (.node (.leaf 51) .empty)) .empty) (.node (
  .node (.node (.leaf 8) .empty) .empty) (.node (.node (.leaf 87) .empty) .empty))) .empty)) (
  .node (.node (.node .empty (.node (.node (.node (.leaf 3) .empty) .empty) .empty)) .empty) (
  .node (.node (.node (.node (.node (.leaf 160) .empty) (.node (.leaf 46) .empty)) (.node
  .empty (.node (.leaf 174) .empty))) (.node (.node (.node (.leaf 34) .empty) (.node (.leaf 74)
  .empty)) (.node (.node (.leaf 102) .empty) .empty))) .empty))) (.node (.node (.node (.node (
  .node (.node (.node (.leaf 10) .empty) .empty) .empty) (.node (.node (.node (.leaf 62) .empty
  ) .empty) .empty)) .empty) (.node (.node (.node (.node (.node (.leaf 56) .empty) (.node (
  .leaf 103) .empty)) .empty) (.node (.node (.node (.leaf 147) .empty) (.node (.leaf 134)
  .empty)) (.node (.node (.leaf 11) .empty) .empty))) .empty)) (.node (.node (.node (.node (
  .node (.node (.leaf 1) .empty) .empty) .empty) (.node (.node (.node (.leaf 6) .empty) .empty)
  (.node (.node (.leaf 39) .empty) .empty))) .empty) (.node (.node (.node (.node (.node (.leaf
  159) .empty) (.node (.leaf 46) .empty)) (.node .empty (.node (.leaf 34) .empty))) (.node (
  .node (.node (.leaf 120) .empty) (.node (.leaf 133) .empty)) (.node (.node (.leaf 6) .empty)
  (.node (.leaf 189) .empty)))) .empty)))) .empty))))) (.node (.node (.node (.node .empty (
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 139) .empty) .empty)
  .empty) .empty) .empty) (.node (.node (.node (.node (.node (.leaf 13) .empty) (.node (.leaf
  128) .empty)) .empty) (.node (.node (.node (.leaf 117) .empty) .empty) (.node (.node (.leaf
  103) .empty) .empty))) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 22)
  .empty) .empty) .empty)) .empty) .empty)) (.node (.node (.node (.node (.node (.node (.node (
  .leaf 13) .empty) .empty) .empty) (.node (.node (.node (.leaf 117) .empty) .empty) .empty))
  .empty) .empty) (.node (.node (.node (.node (.node (.node (.leaf 158) .empty) .empty) .empty)
  (.node (.node (.node (.leaf 28) .empty) .empty) (.node (.node (.leaf 83) .empty) .empty)))
  .empty) .empty))) .empty)) (.node (.node (.node .empty (.node (.node (.node (.node (.node (
  .node (.node (.leaf 140) .empty) .empty) .empty) (.node (.node (.node (.leaf 18) .empty)
  .empty) .empty)) .empty) .empty) .empty)) .empty) .empty)) (.node (.node .empty (.node (.node
  (.node (.node .empty (.node (.node (.node (.node (.node (.leaf 44) .empty) (.node (.leaf 42)
  .empty)) .empty) (.node (.node (.node (.leaf 81) .empty) .empty) (.node (.node (.leaf 44)
  .empty) .empty))) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 118)
  .empty) .empty) .empty)) .empty) .empty)) (.node (.node .empty (.node (.node (.node (.node
  .empty (.node (.leaf 44) .empty)) .empty) .empty) .empty)) (.node (.node (.node .empty (.node
  (.node (.node (.leaf 25) .empty) .empty) .empty)) .empty) .empty))) .empty)) (.node (.node (
  .node (.node .empty (.node (.node (.node .empty (.node (.node (.node (.leaf 118) .empty)
  .empty) .empty)) .empty) .empty)) (.node (.node (.node (.node (.node (.node (.node (.leaf 4)
  .empty) .empty) .empty) (.node (.node (.node (.leaf 86) .empty) .empty) .empty)) .empty)
  .empty) (.node (.node (.node .empty (.node (.node (.node (.leaf 25) .empty) .empty) .empty))
  .empty) .empty))) .empty) .empty))) (.node (.node (.node (.node .empty (.node (.node (.node (
  .node .empty (.node .empty (.node (.node (.node (.leaf 66) .empty) .empty) .empty))) (.node (
  .node .empty (.node (.node (.node (.leaf 64) .empty) .empty) .empty)) .empty)) (.node .empty
  (.node (.node (.node (.node (.node (.leaf 156) .empty) (.node (.leaf 232) .empty)) (.node
  .empty (.node (.leaf 94) .empty))) (.node (.node (.node (.leaf 221) .empty) (.node (.leaf 73)
  .empty)) (.node (.node (.leaf 184) .empty) .empty))) .empty))) (.node (.node (.node (.node (
  .node (.node (.node (.leaf 55) .empty) .empty) .empty) (.node (.node (.node (.leaf 20) .empty
  ) .empty) .empty)) .empty) (.node (.node .empty (.node (.node (.node (.leaf 35) .empty)
  .empty) .empty)) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 26) .empty)
  .empty) .empty)) .empty) (.node (.node (.node .empty (.node .empty (.node (.leaf 94) .empty))
  ) (.node (.node (.node (.leaf 20) .empty) .empty) .empty)) .empty))))) (.node (.node (.node (
  .node (.node (.node (.node (.node (.node (.leaf 58) .empty) .empty) .empty) .empty) .empty) (
  .node (.node (.node (.node (.node (.leaf 206) .empty) (.node (.leaf 228) .empty)) .empty) (
  .node (.node (.node (.leaf 171) .empty) .empty) (.node (.node (.leaf 182) .empty) .empty)))
  .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 64) .empty) .empty) .empty))
  .empty) .empty)) (.node (.node (.node (.node (.node (.node (.node (.leaf 57) .empty) .empty)
  .empty) (.node (.node (.node (.leaf 114) .empty) .empty) .empty)) .empty) .empty) (.node (
  .node (.node (.node (.node (.node (.leaf 201) .empty) .empty) .empty) (.node (.node (.node (
  .leaf 79) .empty) .empty) (.node (.node (.leaf 125) .empty) .empty))) .empty) .empty))) (
  .node (.node (.node (.node .empty (.node .empty (.node (.node (.node (.leaf 76) .empty)
  .empty) .empty))) (.node (.node .empty (.node (.node (.node (.leaf 64) .empty) .empty) .empty
  )) (.node (.node .empty (.node .empty (.node (.leaf 105) .empty))) (.node (.node (.node (
  .leaf 178) .empty) .empty) (.node .empty (.node (.leaf 194) .empty)))))) (.node (.node .empty
  (.node (.node (.node (.node (.leaf 57) .empty) (.node (.leaf 72) .empty)) (.node (.node
  .empty (.leaf 96)) (.node (.leaf 76) .empty))) (.node (.node (.node (.leaf 31) (.leaf 52)) (
  .node (.leaf 91) .empty)) (.node (.node (.leaf 89) .empty) (.node (.leaf 72) .empty))))) (
  .node (.node (.node (.node (.node (.leaf 98) .empty) (.node (.leaf 105) .empty)) (.node
  .empty (.node (.leaf 66) .empty))) (.node (.node (.node (.leaf 66) .empty) (.node (.leaf 98)
  .empty)) (.node (.node (.leaf 126) .empty) .empty))) .empty))) (.node (.node (.node (.node (
  .node (.node (.node (.leaf 57) .empty) .empty) .empty) (.node (.node (.node (.leaf 116)
  .empty) .empty) .empty)) (.node (.node .empty (.node .empty (.node (.leaf 35) .empty))) (
  .node (.node (.node (.leaf 35) .empty) .empty) (.node .empty (.node (.leaf 129) .empty))))) (
  .node (.node .empty (.node (.node (.node (.leaf 27) .empty) .empty) .empty)) .empty)) (.node
  (.node (.node .empty (.node (.node (.node (.leaf 27) .empty) .empty) .empty)) (.node (.node
  .empty (.node .empty (.node (.leaf 20) .empty))) (.node (.node (.node (.leaf 179) .empty)
  .empty) .empty))) (.node (.node (.node (.node (.node (.leaf 164) .empty) (.node (.leaf 72)
  .empty)) (.node .empty (.node (.leaf 105) .empty))) (.node (.node (.node (.leaf 123) .empty)
  (.node (.leaf 129) .empty)) (.node (.node (.leaf 180) .empty) (.node (.leaf 194) .empty))))
  .empty)))))) (.node (.node (.node .empty (.node (.node (.node (.node (.node (.node (.node (
  .leaf 55) .empty) .empty) .empty) (.node (.node (.node (.leaf 115) .empty) .empty) .empty))
  .empty) .empty) .empty)) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 58)
  .empty) .empty) .empty) .empty) (.node (.node .empty (.node .empty (.node (.leaf 94) .empty))
  ) (.node (.node (.node (.leaf 20) .empty) .empty) .empty))) (.node (.node (.node (.node (
  .node (.leaf 57) .empty) (.node (.leaf 72) .empty)) .empty) (.node (.node (.node (.leaf 64)
  .empty) .empty) (.node (.node (.leaf 79) .empty) .empty))) .empty)) (.node (.node (.node
  .empty (.node (.node (.node (.leaf 115) .empty) .empty) .empty)) (.node (.node (.node (.node
  (.leaf 41) .empty) (.node (.leaf 85) .empty)) (.node (.node .empty (.leaf 136)) (.node (.leaf
  96) .empty))) (.node (.node (.node (.leaf 31) (.leaf 41)) (.node (.leaf 41) .empty)) (.node (
  .node (.leaf 41) .empty) (.node (.leaf 193) .empty))))) (.node (.node (.node (.node (.node (
  .leaf 111) .empty) (.node (.leaf 76) .empty)) (.node .empty (.node (.leaf 190) .empty))) (
  .node (.node (.node (.leaf 20) .empty) (.node (.leaf 188) .empty)) (.node (.node (.leaf 26)
  .empty) .empty))) .empty))) (.node (.node (.node (.node (.node (.node (.node (.leaf 10)
  .empty) .empty) .empty) (.node (.node (.node (.leaf 114) .empty) .empty) .empty)) (.node (
  .node (.node (.node (.leaf 58) .empty) (.node (.leaf 129) .empty)) (.node .empty (.node (
  .leaf 52) .empty))) (.node (.node (.node (.leaf 63) (.leaf 48)) (.node (.leaf 134) .empty)) (
  .node (.node (.leaf 11) .empty) (.node (.leaf 84) .empty))))) (.node (.node (.node (.node (
  .node (.leaf 138) .empty) (.node (.leaf 91) .empty)) .empty) (.node (.node (.node (.leaf 10)
  .empty) (.node (.leaf 48) .empty)) (.node (.node (.leaf 39) .empty) .empty))) .empty)) (.node
  (.node (.node (.node (.node (.node (.leaf 110) .empty) .empty) .empty) (.node (.node (.node (
  .leaf 144) .empty) .empty) (.node (.node (.leaf 39) .empty) .empty))) .empty) (.node (.node (
  .node (.node (.node (.leaf 164) .empty) (.node (.leaf 179) .empty)) (.node .empty (.node (
  .leaf 20) .empty))) (.node (.node (.node (.leaf 222) .empty) (.node (.leaf 84) .empty)) (
  .node (.node (.leaf 84) .empty) (.node (.leaf 193) .empty)))) .empty))))) (.node (.node (
  .node (.node (.node (.node (.node (.node (.node (.leaf 197) .empty) .empty) .empty) .empty)
  .empty) (.node (.node (.node (.node (.node (.leaf 155) .empty) (.node (.leaf 171) .empty))
  .empty) (.node (.node (.node (.leaf 64) .empty) .empty) (.node (.node (.leaf 152) .empty)
  .empty))) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 115) .empty)
  .empty) .empty)) .empty) (.node (.node (.node (.node (.node (.leaf 98) .empty) (.node (.leaf
  231) .empty)) (.node .empty (.node (.leaf 66) .empty))) (.node (.node (.node (.leaf 66)
  .empty) (.node (.leaf 35) .empty)) (.node (.node (.leaf 227) .empty) .empty))) .empty))) (
  .node (.node (.node (.node (.node (.node (.node (.leaf 55) .empty) .empty) .empty) (.node (
  .node (.node (.leaf 20) .empty) .empty) .empty)) .empty) (.node (.node (.node (.node (.node (
  .leaf 4) .empty) (.node (.leaf 28) .empty)) .empty) (.node (.node (.node (.leaf 55) .empty) (
  .node (.leaf 48) .empty)) (.node (.node (.leaf 78) .empty) .empty))) .empty)) (.node (.node (
  .node (.node (.node (.node (.leaf 78) .empty) .empty) .empty) (.node (.node (.node (.leaf 26)
  .empty) .empty) (.node (.node (.leaf 148) .empty) .empty))) .empty) .empty))) .empty))) (
  .node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 138)
  .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node (.node (.node (.node (.node (
  .node (.node (.leaf 198) .empty) .empty) .empty) (.node (.node (.node (.leaf 114) .empty)
  .empty) .empty)) .empty) .empty) .empty)) (.node (.node (.node (.node .empty (.node (.node
  .empty (.node .empty (.node (.leaf 73) .empty))) (.node (.node (.node (.leaf 55) .empty)
  .empty) .empty))) (.node (.node (.node (.node (.node (.leaf 58) .empty) (.node (.leaf 181)
  .empty)) .empty) (.node (.node (.node (.leaf 28) .empty) .empty) (.node (.node (.leaf 83)
  .empty) .empty))) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 55) .empty
  ) .empty) .empty)) .empty) (.node (.node (.node (.node (.node (.leaf 4) .empty) (.node (.leaf
  28) .empty)) (.node .empty (.node (.leaf 35) .empty))) (.node (.node (.node (.leaf 35) .empty
  ) (.node (.leaf 131) .empty)) (.node (.node (.leaf 78) .empty) .empty))) .empty))) (.node (
  .node (.node (.node (.node (.node (.node (.leaf 4) .empty) .empty) .empty) (.node (.node (
  .node (.leaf 63) .empty) .empty) .empty)) (.node (.node (.node .empty (.node (.leaf 48)
  .empty)) (.node .empty (.node (.leaf 48) .empty))) (.node (.node (.node (.leaf 173) .empty)
  .empty) (.node .empty (.node (.leaf 48) .empty))))) (.node (.node (.node (.node .empty (.node
  (.leaf 183) .empty)) .empty) (.node (.node (.node (.leaf 220) .empty) .empty) .empty)) .empty
  )) (.node (.node (.node .empty (.node (.node (.node (.leaf 78) .empty) .empty) .empty))
  .empty) (.node (.node (.node (.node (.node (.leaf 138) .empty) (.node (.leaf 91) .empty)) (
  .node .empty (.node (.leaf 98) .empty))) (.node (.node (.node (.leaf 10) .empty) (.node (
  .leaf 134) .empty)) (.node (.node (.leaf 39) .empty) (.node (.leaf 41) .empty)))) .empty)))))
  (.node (.node (.node (.node .empty (.node (.node (.node (.node (.node (.leaf 58) .empty) (
  .node (.leaf 181) .empty)) .empty) (.node (.node (.node (.leaf 28) .empty) .empty) (.node (
  .node (.leaf 83) .empty) .empty))) .empty)) (.node (.node (.node .empty (.node (.node (.node
  (.leaf 55) .empty) .empty) .empty)) .empty) .empty)) (.node (.node (.node (.node (.node (
  .node (.node (.leaf 4) .empty) .empty) .empty) (.node (.node (.node (.leaf 63) .empty) .empty
  ) .empty)) .empty) (.node (.node (.node (.node .empty (.node (.leaf 48) .empty)) .empty) (
  .node (.node (.node (.leaf 173) .empty) .empty) .empty)) .empty)) (.node (.node (.node .empty
  (.node (.node (.node (.leaf 78) .empty) .empty) .empty)) .empty) .empty))) (.node (.node (
  .node (.node .empty (.node (.node .empty (.node .empty (.node (.leaf 184) .empty))) (.node (
  .node (.node (.leaf 67) .empty) .empty) .empty))) (.node (.node (.node (.node (.node (.leaf
  199) .empty) (.node (.leaf 182) .empty)) .empty) (.node (.node (.node (.leaf 79) .empty)
  .empty) (.node (.node (.leaf 125) .empty) .empty))) (.node (.node .empty (.node (.node .empty
  (.leaf 89)) (.node (.leaf 67) .empty))) (.node (.node (.node (.leaf 67) .empty) .empty) (
  .node .empty (.node (.leaf 196) .empty)))))) (.node (.node (.node .empty (.node (.node (.node
  (.leaf 67) .empty) .empty) .empty)) (.node (.node (.node (.node (.leaf 53) .empty) (.node (
  .leaf 79) .empty)) (.node (.node .empty (.leaf 195)) (.node (.leaf 89) .empty))) (.node (
  .node (.node (.leaf 63) (.leaf 53)) (.node (.leaf 53) .empty)) (.node (.node (.leaf 53)
  .empty) (.node (.leaf 196) .empty))))) (.node (.node (.node (.node (.node (.leaf 92) .empty)
  (.node (.leaf 152) .empty)) (.node .empty (.node (.leaf 233) .empty))) (.node (.node (.node (
  .leaf 67) .empty) (.node (.leaf 92) .empty)) (.node (.node (.leaf 148) .empty) .empty)))
  .empty))) (.node (.node (.node (.node (.node (.node (.node (.leaf 92) .empty) .empty) .empty)
  (.node (.node (.node (.leaf 63) .empty) .empty) .empty)) (.node (.node (.node .empty (.node (
  .leaf 125) .empty)) (.node .empty (.node (.leaf 92) .empty))) (.node (.node (.node (.leaf 92)
  .empty) .empty) (.node .empty (.node (.leaf 53) .empty))))) (.node (.node (.node (.node
  .empty (.node (.leaf 125) .empty)) .empty) (.node (.node (.node (.leaf 92) .empty) .empty)
  .empty)) (.node (.node (.node .empty (.node (.leaf 137) .empty)) (.node (.node .empty (.leaf
  137)) (.node (.leaf 240) .empty))) (.node (.node (.node (.leaf 137) .empty) .empty) (.node
  .empty (.node (.leaf 137) .empty)))))) (.node (.node (.node .empty (.node (.node (.node (
  .leaf 169) .empty) .empty) .empty)) (.node (.node .empty (.node .empty (.node (.leaf 89)
  .empty))) (.node (.node (.node (.leaf 67) .empty) .empty) (.node .empty (.node (.leaf 89)
  .empty))))) (.node (.node (.node (.node (.node (.leaf 53) .empty) (.node (.leaf 79) .empty))
  (.node .empty (.node (.leaf 67) .empty))) (.node (.node (.node (.leaf 63) .empty) (.node (
  .leaf 53) .empty)) (.node (.node (.leaf 53) .empty) (.node (.leaf 195) .empty)))) .empty)))))
  ) (.node (.node (.node (.node .empty (.node (.node (.node .empty (.node (.node (.node (.leaf
  214) .empty) .empty) .empty)) .empty) .empty)) (.node (.node (.node (.node (.node (.node (
  .node (.leaf 78) .empty) .empty) .empty) (.node (.node (.node (.leaf 144) .empty) .empty)
  .empty)) .empty) .empty) (.node (.node (.node .empty (.node (.node (.node (.leaf 169) .empty)
  .empty) .empty)) .empty) .empty))) (.node (.node (.node (.node .empty (.node .empty (.node (
  .node (.node (.leaf 66) .empty) .empty) .empty))) (.node (.node .empty (.node (.node (.node (
  .leaf 64) .empty) .empty) .empty)) .empty)) (.node (.node .empty (.node (.node .empty (.node
  .empty (.node (.leaf 76) .empty))) (.node (.node (.node (.leaf 123) .empty) .empty) (.node
  .empty (.node (.leaf 72) .empty))))) (.node (.node (.node (.node (.node (.leaf 111) .empty) (
  .node (.leaf 76) .empty)) (.node .empty (.node (.leaf 190) .empty))) (.node (.node (.node (
  .leaf 76) .empty) (.node (.leaf 52) .empty)) (.node (.node (.leaf 26) .empty) .empty)))
  .empty))) (.node (.node (.node (.node (.node (.node (.node (.leaf 57) .empty) .empty) .empty)
  (.node (.node (.node (.leaf 116) .empty) .empty) .empty)) (.node (.node .empty (.node .empty
  (.node (.leaf 188) .empty))) (.node (.node (.node (.leaf 27) .empty) .empty) (.node .empty (
  .node (.leaf 91) .empty))))) (.node (.node .empty (.node (.node (.node (.leaf 35) .empty)
  .empty) .empty)) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 27) .empty)
  .empty) .empty)) (.node (.node .empty (.node .empty (.node (.leaf 96) .empty))) (.node (.node
  (.node (.leaf 178) .empty) .empty) .empty))) (.node (.node (.node (.node (.node (.leaf 57)
  .empty) (.node (.leaf 72) .empty)) (.node .empty (.node (.leaf 76) .empty))) (.node (.node (
  .node (.leaf 31) .empty) (.node (.leaf 52) .empty)) (.node (.node (.leaf 89) .empty) (.node (
  .leaf 96) .empty)))) .empty))))) (.node (.node (.node (.node (.node (.node (.node (.node (
  .node (.leaf 58) .empty) .empty) .empty) .empty) .empty) (.node (.node (.node (.node (.node (
  .leaf 57) .empty) (.node (.leaf 72) .empty)) .empty) (.node (.node (.node (.leaf 64) .empty)
  .empty) (.node (.node (.leaf 79) .empty) .empty))) .empty)) (.node (.node (.node .empty (
  .node (.node (.node (.leaf 115) .empty) .empty) .empty)) .empty) (.node (.node (.node (.node
  (.node (.leaf 98) .empty) (.node (.leaf 105) .empty)) (.node .empty (.node (.leaf 66) .empty)
  )) (.node (.node (.node (.leaf 20) .empty) (.node (.leaf 35) .empty)) (.node (.node (.leaf
  126) .empty) .empty))) .empty))) (.node (.node (.node (.node (.node (.node (.node (.leaf 10)
  .empty) .empty) .empty) (.node (.node (.node (.leaf 114) .empty) .empty) .empty)) .empty) (
  .node (.node (.node (.node (.node (.leaf 58) .empty) (.node (.leaf 129) .empty)) .empty) (
  .node (.node (.node (.leaf 63) .empty) (.node (.leaf 48) .empty)) (.node (.node (.leaf 11)
  .empty) .empty))) .empty)) (.node (.node (.node (.node (.node (.node (.leaf 110) .empty)
  .empty) .empty) (.node (.node (.node (.leaf 144) .empty) .empty) (.node (.node (.leaf 39)
  .empty) .empty))) .empty) (.node (.node (.node (.node (.node (.leaf 41) .empty) (.node (.leaf
  85) .empty)) (.node .empty (.node (.leaf 105) .empty))) (.node (.node (.node (.leaf 31)
  .empty) (.node (.leaf 41) .empty)) (.node (.node (.leaf 41) .empty) (.node (.leaf 136) .empty
  )))) .empty)))) .empty)))))) (.node (.node .empty (.node (.node (.node (.node .empty (.node (
  .node (.node (.node .empty (.node .empty (.node (.node (.node (.leaf 37) .empty) .empty)
  .empty))) (.node (.node .empty (.node (.node (.node (.leaf 99) .empty) .empty) .empty))
  .empty)) (.node .empty (.node (.node (.node .empty (.node .empty (.node (.leaf 70) .empty)))
  (.node (.node (.node (.leaf 65) .empty) .empty) .empty)) .empty))) (.node (.node (.node (
  .node (.node (.node (.node (.leaf 9) .empty) .empty) .empty) (.node (.node (.node (.leaf 17)
  .empty) .empty) .empty)) .empty) (.node (.node .empty (.node (.node (.node (.leaf 18) .empty)
  .empty) .empty)) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 80) .empty)
  .empty) .empty)) .empty) (.node (.node (.node .empty (.node .empty (.node (.leaf 191) .empty)
  )) (.node (.node (.node (.leaf 17) .empty) .empty) .empty)) .empty))))) (.node (.node (.node
  (.node .empty (.node (.node .empty (.node (.node (.node (.leaf 33) .empty) .empty) .empty))
  .empty)) .empty) (.node (.node (.node (.node (.node (.node (.node (.leaf 9) .empty) .empty)
  .empty) (.node (.node (.node (.leaf 119) .empty) .empty) .empty)) .empty) .empty) (.node (
  .node (.node .empty (.node (.node (.node (.leaf 36) .empty) .empty) .empty)) .empty) .empty))
  ) .empty)) (.node (.node (.node .empty (.node (.node (.node (.node .empty (.node (.node (
  .node (.leaf 24) .empty) .empty) .empty)) .empty) .empty) .empty)) (.node (.node (.node (
  .node .empty (.node .empty (.node (.node (.node (.leaf 38) .empty) .empty) .empty))) (.node (
  .node .empty (.node (.node (.node (.leaf 21) .empty) .empty) .empty)) .empty)) (.node (.node
  .empty (.node (.node .empty (.node .empty (.node (.leaf 77) .empty))) (.node (.node (.node (
  .leaf 21) .empty) .empty) (.node .empty (.node (.leaf 77) .empty))))) (.node (.node (.node (
  .node (.node (.leaf 209) .empty) (.node (.leaf 151) .empty)) (.node .empty (.node (.leaf 238)
  .empty))) (.node (.node (.node (.leaf 176) .empty) (.node (.leaf 50) .empty)) (.node (.node (
  .leaf 149) .empty) .empty))) .empty))) (.node (.node (.node (.node (.node (.node (.node (
  .leaf 9) .empty) .empty) .empty) (.node (.node (.node (.leaf 21) .empty) .empty) .empty)) (
  .node (.node .empty (.node .empty (.node (.leaf 50) .empty))) (.node (.node (.node (.leaf 50)
  .empty) .empty) (.node .empty (.node (.leaf 51) .empty))))) (.node (.node .empty (.node (
  .node (.node (.leaf 34) .empty) .empty) .empty)) .empty)) (.node (.node (.node .empty (.node
  (.node (.node (.leaf 123) .empty) .empty) .empty)) .empty) (.node (.node (.node (.node (.node
  (.leaf 60) .empty) (.node (.leaf 71) .empty)) (.node .empty (.node (.leaf 71) .empty))) (
  .node (.node (.node (.leaf 21) .empty) (.node (.leaf 50) .empty)) (.node (.node (.leaf 149)
  .empty) (.node (.leaf 122) .empty)))) .empty))))) (.node (.node (.node (.node (.node (.node (
  .node (.node (.node (.leaf 0) .empty) .empty) .empty) .empty) .empty) (.node (.node (.node (
  .node (.node (.leaf 143) .empty) (.node (.leaf 104) .empty)) .empty) (.node (.node (.node (
  .leaf 119) .empty) .empty) (.node (.node (.leaf 69) .empty) .empty))) .empty)) (.node (.node
  (.node .empty (.node (.node (.node (.leaf 19) .empty) .empty) .empty)) .empty) (.node (.node
  (.node (.node (.node (.leaf 113) .empty) (.node (.leaf 37) .empty)) (.node .empty (.node (
  .leaf 93) .empty))) (.node (.node (.node (.leaf 93) .empty) (.node (.leaf 30) .empty)) (.node
  (.node (.leaf 30) .empty) .empty))) .empty))) (.node (.node (.node (.node (.node (.node (
  .node (.leaf 2) .empty) .empty) .empty) (.node (.node (.node (.leaf 24) .empty) .empty)
  .empty)) .empty) (.node (.node (.node (.node (.node (.leaf 111) .empty) (.node (.leaf 45)
  .empty)) .empty) (.node (.node (.node (.leaf 30) .empty) (.node (.leaf 52) .empty)) (.node (
  .node (.leaf 100) .empty) .empty))) .empty)) (.node (.node (.node (.node (.node (.node (.leaf
  142) .empty) .empty) .empty) (.node (.node (.node (.leaf 30) .empty) .empty) (.node (.node (
  .leaf 26) .empty) .empty))) .empty) .empty))) .empty))) (.node (.node (.node (.node (.node (
  .node (.node (.node (.node (.node (.node (.leaf 0) .empty) .empty) .empty) .empty) .empty)
  .empty) .empty) (.node (.node (.node (.node (.node (.node (.node (.leaf 2) .empty) .empty)
  .empty) (.node (.node (.node (.leaf 17) .empty) .empty) .empty)) .empty) .empty) .empty)) (
  .node (.node (.node (.node .empty (.node .empty (.node (.node (.node (.leaf 49) .empty)
  .empty) .empty))) (.node (.node .empty (.node (.node (.node (.leaf 36) .empty) .empty) .empty
  )) .empty)) (.node .empty (.node (.node (.node (.node (.node (.leaf 0) .empty) (.node (.leaf
  69) .empty)) (.node .empty (.node (.leaf 88) .empty))) (.node (.node (.node (.leaf 2) .empty)
  (.node (.leaf 74) .empty)) (.node (.node (.leaf 86) .empty) .empty))) .empty))) (.node (.node
  (.node (.node (.node (.node (.node (.leaf 0) .empty) .empty) .empty) (.node (.node (.node (
  .leaf 2) .empty) .empty) .empty)) (.node (.node .empty (.node .empty (.node (.leaf 90) .empty
  ))) (.node (.node (.node (.leaf 90) .empty) .empty) (.node .empty (.node (.leaf 91) .empty)))
  )) (.node (.node .empty (.node (.node (.node (.leaf 108) .empty) .empty) .empty)) .empty)) (
  .node (.node (.node .empty (.node (.node (.node (.leaf 27) .empty) .empty) .empty)) .empty) (
  .node (.node (.node (.node (.node (.leaf 107) .empty) (.node (.leaf 51) .empty)) (.node
  .empty (.node (.leaf 15) .empty))) (.node (.node (.node (.leaf 120) .empty) (.node (.leaf 133
  ) .empty)) (.node (.node (.leaf 87) .empty) (.node (.leaf 16) .empty)))) .empty))))) (.node (
  .node (.node (.node .empty (.node (.node .empty (.node (.node (.node (.leaf 22) .empty)
  .empty) .empty)) .empty)) .empty) (.node (.node (.node (.node (.node (.node (.node (.leaf 108
  ) .empty) .empty) .empty) (.node (.node (.node (.leaf 18) .empty) .empty) .empty)) .empty) (
  .node (.node .empty (.node (.node (.node (.leaf 172) .empty) .empty) .empty)) .empty)) (.node
  (.node (.node .empty (.node (.node (.node (.leaf 7) .empty) .empty) .empty)) .empty) .empty))
  ) .empty)) (.node (.node (.node .empty (.node (.node (.node (.node (.node (.node (.node (
  .leaf 7) .empty) .empty) .empty) (.node (.node (.node (.leaf 116) .empty) .empty) .empty))
  .empty) .empty) (.node (.node (.node .empty (.node (.node (.node (.leaf 27) .empty) .empty)
  .empty)) .empty) .empty))) (.node (.node (.node (.node .empty (.node .empty (.node (.node (
  .node (.leaf 168) .empty) .empty) .empty))) (.node (.node .empty (.node (.node (.node (.leaf
  82) .empty) .empty) .empty)) .empty)) (.node (.node .empty (.node (.node .empty (.node .empty
  (.node (.leaf 77) .empty))) (.node (.node (.node (.leaf 77) .empty) .empty) .empty))) (.node
  (.node (.node (.node (.node (.leaf 162) .empty) (.node (.leaf 54) .empty)) (.node .empty (
  .node (.leaf 95) .empty))) (.node (.node (.node (.leaf 23) .empty) (.node (.leaf 45) .empty))
  (.node (.node (.leaf 96) .empty) .empty))) .empty))) (.node (.node (.node (.node (.node (
  .node (.node (.leaf 9) .empty) .empty) .empty) (.node (.node (.node (.leaf 165) .empty)
  .empty) .empty)) (.node (.node .empty (.node .empty (.node (.leaf 132) .empty))) (.node (
  .node (.node (.leaf 36) .empty) .empty) .empty))) (.node (.node .empty (.node (.node (.node (
  .leaf 22) .empty) .empty) .empty)) .empty)) (.node (.node (.node .empty (.node (.node (.node
  (.leaf 36) .empty) .empty) .empty)) (.node (.node .empty (.node .empty (.node (.leaf 54)
  .empty))) (.node (.node (.node (.leaf 23) .empty) .empty) .empty))) (.node (.node (.node
  .empty (.node .empty (.node (.leaf 95) .empty))) (.node (.node (.node (.leaf 23) .empty)
  .empty) .empty)) .empty))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (
  .leaf 107) .empty) .empty) .empty) .empty) .empty) (.node (.node (.node (.node (.node (.leaf
  14) .empty) (.node (.leaf 33) .empty)) .empty) (.node (.node (.node (.leaf 33) .empty) .empty
  ) (.node (.node (.leaf 101) .empty) .empty))) .empty)) (.node (.node (.node .empty (.node (
  .node (.node (.leaf 24) .empty) .empty) .empty)) .empty) (.node (.node (.node (.node (.node (
  .leaf 15) .empty) (.node (.leaf 71) .empty)) (.node .empty (.node (.leaf 37) .empty))) (.node
  (.node (.node (.leaf 24) .empty) (.node (.leaf 15) .empty)) (.node (.node (.leaf 15) .empty)
  .empty))) .empty))) (.node (.node (.node (.node (.node (.node (.node (.leaf 109) .empty)
  .empty) .empty) (.node (.node (.node (.leaf 17) .empty) .empty) .empty)) .empty) (.node (
  .node (.node (.node (.node (.leaf 161) .empty) (.node (.leaf 14) .empty)) .empty) (.node (
  .node (.node (.leaf 109) .empty) (.node (.leaf 52) .empty)) (.node (.node (.leaf 12) .empty)
  .empty))) .empty)) (.node (.node (.node (.node (.node (.node (.leaf 12) .empty) .empty)
  .empty) (.node (.node (.node (.leaf 31) .empty) .empty) (.node (.node (.leaf 124) .empty)
  .empty))) .empty) (.node (.node (.node (.node (.node (.leaf 16) .empty) (.node (.leaf 33)
  .empty)) (.node .empty (.node (.leaf 95) .empty))) (.node (.node (.node (.leaf 122) .empty) (
  .node (.leaf 16) .empty)) (.node (.node (.leaf 16) .empty) (.node (.leaf 192) .empty))))
  .empty)))) .empty))))) (.node (.node (.node (.node .empty (.node (.node (.node (.node (.node
  (.node (.node (.node (.node (.leaf 97) .empty) .empty) .empty) .empty) .empty) (.node (.node
  (.node (.node (.node (.leaf 14) .empty) (.node (.leaf 150) .empty)) .empty) (.node (.node (
  .node (.leaf 43) .empty) .empty) (.node (.node (.leaf 101) .empty) .empty))) .empty)) (.node
  (.node (.node .empty (.node (.node (.node (.leaf 146) .empty) .empty) .empty)) .empty) .empty
  )) (.node (.node (.node (.node (.node (.node (.node (.leaf 8) .empty) .empty) .empty) (.node
  (.node (.node (.leaf 145) .empty) .empty) .empty)) .empty) .empty) (.node (.node (.node (
  .node (.node (.node (.leaf 12) .empty) .empty) .empty) (.node (.node (.node (.leaf 8) .empty)
  .empty) (.node (.node (.leaf 124) .empty) .empty))) .empty) .empty))) .empty)) (.node (.node
  (.node .empty (.node (.node (.node (.node (.node (.node (.node (.leaf 3) .empty) .empty)
  .empty) (.node (.node (.node (.leaf 19) .empty) .empty) .empty)) .empty) .empty) .empty))
  .empty) (.node (.node (.node (.node .empty (.node (.node (.node (.node (.node (.leaf 46)
  .empty) (.node (.leaf 104) .empty)) .empty) (.node (.node (.node (.leaf 32) .empty) .empty) (
  .node (.node (.leaf 29) .empty) .empty))) .empty)) (.node (.node (.node .empty (.node (.node
  (.node (.leaf 65) .empty) .empty) .empty)) .empty) (.node (.node (.node (.node .empty (.node
  (.leaf 99) .empty)) .empty) (.node .empty (.node (.node (.leaf 68) .empty) .empty))) .empty))
  ) (.node (.node .empty (.node (.node (.node (.node .empty (.node (.leaf 29) .empty)) .empty)
  (.node .empty (.node (.node (.leaf 7) .empty) .empty))) .empty)) (.node (.node (.node (.node
  (.node (.node (.leaf 7) .empty) .empty) .empty) (.node (.node (.node (.leaf 80) .empty)
  .empty) (.node (.node (.leaf 126) .empty) .empty))) .empty) .empty))) .empty))) (.node (.node
  .empty (.node (.node (.node (.node .empty (.node (.node (.node (.node (.node (.leaf 13)
  .empty) (.node (.leaf 14) .empty)) .empty) (.node (.node (.node (.leaf 8) .empty) .empty) (
  .node (.node (.leaf 12) .empty) .empty))) .empty)) (.node (.node (.node .empty (.node (.node
  (.node (.leaf 22) .empty) .empty) .empty)) .empty) .empty)) (.node (.node .empty (.node (
  .node (.node (.node .empty (.node (.leaf 42) .empty)) .empty) (.node .empty (.node (.node (
  .leaf 11) .empty) .empty))) .empty)) (.node (.node (.node (.node (.node (.node (.leaf 11)
  .empty) .empty) .empty) (.node (.node (.node (.leaf 40) .empty) .empty) (.node (.node (.leaf
  83) .empty) .empty))) .empty) .empty))) .empty)) (.node (.node (.node (.node (.node (.node (
  .node (.node (.node (.node (.leaf 1) .empty) .empty) .empty) .empty) .empty) .empty) (.node (
  .node (.node .empty (.node (.node (.node (.leaf 167) .empty) .empty) .empty)) .empty) .empty)
  ) (.node (.node (.node (.node (.node (.node (.node (.leaf 6) .empty) .empty) .empty) (.node (
  .node (.node (.leaf 62) .empty) .empty) .empty)) .empty) .empty) (.node (.node (.node (.node
  (.node (.node (.leaf 110) .empty) .empty) .empty) (.node (.node (.node (.leaf 40) .empty)
  .empty) (.node (.node (.leaf 39) .empty) .empty))) .empty) .empty))) .empty) (.node (.node (
  .node (.node .empty (.node (.node (.node (.node (.node (.leaf 46) .empty) (.node (.leaf 43)
  .empty)) .empty) (.node (.node (.node (.leaf 43) .empty) .empty) (.node (.node (.leaf 85)
  .empty) .empty))) .empty)) (.node (.node (.node .empty (.node (.node (.node (.leaf 23) .empty
  ) .empty) .empty)) .empty) (.node (.node (.node (.node .empty (.node (.leaf 177) .empty))
  .empty) (.node .empty (.node (.node (.leaf 68) .empty) .empty))) .empty))) (.node (.node
  .empty (.node (.node (.node (.node .empty (.node (.leaf 85) .empty)) .empty) (.node .empty (
  .node (.node (.leaf 40) .empty) .empty))) .empty)) (.node (.node (.node (.node (.node (.node
  (.leaf 6) .empty) .empty) .empty) (.node (.node (.node (.leaf 31) .empty) .empty) (.node (
  .node (.leaf 40) .empty) .empty))) .empty) (.node (.node (.node (.node .empty (.node (.leaf
  43) .empty)) .empty) (.node .empty (.node (.node (.leaf 136) .empty) .empty))) .empty))))
  .empty)))) .empty))))

end PackedData

section Verification

private theorem wSub0_valid : wSub0.all witnessValid = true := by rfl
private theorem wSub1_valid : wSub1.all witnessValid = true := by rfl
private theorem wSub2_valid : wSub2.all witnessValid = true := by rfl
private theorem wSub3_valid : wSub3.all witnessValid = true := by rfl
private theorem wSub4_valid : wSub4.all witnessValid = true := by rfl
private theorem wSub5_valid : wSub5.all witnessValid = true := by rfl
private theorem wSub6_valid : wSub6.all witnessValid = true := by rfl
private theorem wSub7_valid : wSub7.all witnessValid = true := by rfl
private theorem wSub8_valid : wSub8.all witnessValid = true := by rfl
private theorem wSub9_valid : wSub9.all witnessValid = true := by rfl
private theorem wSub10_valid : wSub10.all witnessValid = true := by rfl
private theorem wSub11_valid : wSub11.all witnessValid = true := by rfl
private theorem wSub12_valid : wSub12.all witnessValid = true := by rfl
private theorem wSub13_valid : wSub13.all witnessValid = true := by rfl
private theorem wSub14_valid : wSub14.all witnessValid = true := by rfl
private theorem wSub15_valid : wSub15.all witnessValid = true := by rfl

/-- Kernel verification of all 242 packed witness paths in `witnessTree`. -/
theorem witnessTree_valid : witnessTree.all witnessValid = true := by
  rw [witnessTree]
  simp only [WTree.all_node,
    wSub0_valid, wSub1_valid, wSub2_valid, wSub3_valid,
    wSub4_valid, wSub5_valid, wSub6_valid, wSub7_valid,
    wSub8_valid, wSub9_valid, wSub10_valid, wSub11_valid,
    wSub12_valid, wSub13_valid, wSub14_valid, wSub15_valid, Bool.and_self]

private theorem monoI0_0_ok : checkMonoForI0 witnessTree witnessHintTrie 0 = true := by rfl
private theorem monoI0_1_ok : checkMonoForI0 witnessTree witnessHintTrie 1 = true := by rfl
private theorem monoI0_2_ok : checkMonoForI0 witnessTree witnessHintTrie 2 = true := by rfl
private theorem monoI0_3_ok : checkMonoForI0 witnessTree witnessHintTrie 3 = true := by rfl
private theorem monoI0_4_ok : checkMonoForI0 witnessTree witnessHintTrie 4 = true := by rfl
private theorem monoI0_5_ok : checkMonoForI0 witnessTree witnessHintTrie 5 = true := by rfl
private theorem monoI0_6_ok : checkMonoForI0 witnessTree witnessHintTrie 6 = true := by rfl
private theorem monoI0_7_ok : checkMonoForI0 witnessTree witnessHintTrie 7 = true := by rfl
private theorem monoI0_8_ok : checkMonoForI0 witnessTree witnessHintTrie 8 = true := by rfl
private theorem monoI0_9_ok : checkMonoForI0 witnessTree witnessHintTrie 9 = true := by rfl
private theorem monoI0_10_ok : checkMonoForI0 witnessTree witnessHintTrie 10 = true := by rfl
private theorem monoI0_11_ok : checkMonoForI0 witnessTree witnessHintTrie 11 = true := by rfl
private theorem monoI0_12_ok : checkMonoForI0 witnessTree witnessHintTrie 12 = true := by rfl
private theorem monoI0_13_ok : checkMonoForI0 witnessTree witnessHintTrie 13 = true := by rfl

/-- Kernel verification that all 1,067 normalized $4 \times 4$ configurations outside
`{cfgA, cfgB, cfgC, cfgD}` are covered by a validated witness in `witnessTree`. -/
theorem allMonotone_ok :
    (List.range 14).all (checkMonoForI0 witnessTree witnessHintTrie) = true := by
  have heq : List.range 14 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := by rfl
  rw [heq]
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    monoI0_0_ok, monoI0_1_ok, monoI0_2_ok, monoI0_3_ok, monoI0_4_ok, monoI0_5_ok, monoI0_6_ok,
    monoI0_7_ok, monoI0_8_ok, monoI0_9_ok, monoI0_10_ok, monoI0_11_ok, monoI0_12_ok, monoI0_13_ok]

end Verification

end Papers.arxiv_2406_00401
