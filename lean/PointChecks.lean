import Mathlib.Data.Nat.Squarefree

/-!
# Exact coordinates and local evaluations for the rational rank witnesses

The curve equations are cleared of the two rational denominators. Each
row checks the prime and the additive quadratic character of each column.
The torsion columns precede the other points, in the order of docs/blocks.md.
The argument interpreting these characters is separate.
-/

namespace A062694.Points

structure RatPoint where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def onCurve (n e : ℤ) (split : Bool) (P : RatPoint) : Bool :=
  let linear := if split then -n^2 else 4*n^2 - 3*e^2
  decide (0 < P.b ∧ 0 < P.d ∧ P.c ≠ 0 ∧
    P.c^2 * P.b^3 = P.a * (P.a^2 - 6*e*P.a*P.b + linear*P.b^2)*P.d^2)

def column (r : ℤ) (P : RatPoint) : ℤ := (P.a - r*P.b)*P.b

def testEntries (p : ℕ) : List ℤ → ℕ → Bool
  | [], mask => mask == 0
  | z :: zs, mask =>
    let u := z % (p : ℤ)
    let value := u^((p-1)/2) % (p : ℤ)
    (value == (if mask % 2 = 0 then 1 else (p : ℤ) - 1)) &&
      testEntries p zs (mask / 2)

def testRow (n e : ℤ) (split : Bool) (pts : List RatPoint)
    (p r mask : ℕ) : Bool :=
  let pp : ℤ := p
  let a : ℤ := r
  decide (p.Prime ∧ 2 < p ∧ n % pp ≠ 0) &&
  if split then
    if r = 0 then testEntries p ((-1) :: n :: pts.map (column 0)) mask
    else r == 1 && testEntries p ((-n) :: 2 :: pts.map (column n)) mask
  else
    let d : ℤ := if e = 0 then -1 else 2
    let root := 3*e + 2*n*a
    decide ((a^2-d) % pp = 0) &&
      testEntries p ((-root) :: pts.map (column root)) mask

def check (n : ℕ) (e : ℤ) (split : Bool) (pts : List RatPoint)
    (rows : List (ℕ × ℕ × ℕ)) : Bool :=
  let m : ℤ := n
  decide (0 < n ∧ n ≤ 488047 ∧ Squarefree n) &&
  (if split then decide (e = 0 ∧ pts.length = 4 ∧ rows.length = 6)
   else decide ((e = 0 ∨ e = m ∨ e = -m) ∧ pts.length = 3 ∧ rows.length = 4)) &&
  pts.all (onCurve m e split) &&
  rows.all (fun t => testRow m e split pts t.1 t.2.1 t.2.2)

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem input_42486 : check 42486 (0) false
    [⟨644809, 4, 585310715, 8⟩,
     ⟨35721, 1, 17421075, 1⟩,
     ⟨3069504, 49, 9062710560, 343⟩]
    [(5, 2, 14), (13, 5, 3), (17, 4, 7), (37, 6, 8)] = true := by
  decide +kernel

#print axioms input_42486

theorem input_68839 : check 68839 (0) false
    [⟨89298, 1, 49038132, 1⟩,
     ⟨36480898, 729, 645014983652, 19683⟩,
     ⟨2397762, 169, 36219975804, 2197⟩]
    [(5, 2, 10), (5, 3, 4), (29, 12, 8), (37, 31, 11)] = true := by
  decide +kernel

#print axioms input_68839

theorem input_80189 : check 80189 (0) false
    [⟨656829, 1, 547965675, 1⟩,
     ⟨404496, 1, 276742680, 1⟩,
     ⟨6058324, 81, 35280871460, 729⟩]
    [(13, 5, 11), (29, 12, 8), (29, 17, 2), (41, 9, 15)] = true := by
  decide +kernel

#print axioms input_80189

theorem input_82205 : check 82205 (0) false
    [⟨3370405, 9, 6757662025, 27⟩,
     ⟨32947600, 9, 189309849400, 27⟩,
     ⟨1112889600, 22201, 127300239117600, 3307949⟩]
    [(13, 5, 11), (17, 4, 9), (29, 12, 7), (61, 11, 1)] = true := by
  decide +kernel

#print axioms input_82205

theorem input_83845 : check 83845 (0) false
    [⟨24231205, 9, 119509728425, 27⟩,
     ⟨620117620, 3249, 20555673289100, 185193⟩,
     ⟨488365801, 2304, 13761369967499, 110592⟩]
    [(13, 5, 15), (13, 8, 9), (17, 4, 8), (29, 12, 10)] = true := by
  decide +kernel

#print axioms input_83845

theorem input_88502 : check 88502 (0) false
    [⟨23474025, 49, 121246468995, 343⟩,
     ⟨7033104, 25, 22036518192, 125⟩,
     ⟨592386921, 3025, 19434888134781, 166375⟩]
    [(13, 5, 15), (29, 12, 8), (37, 6, 9), (41, 9, 13)] = true := by
  decide +kernel

#print axioms input_88502

theorem input_92045 : check 92045 (0) false
    [⟨4142025, 64, 25416846075, 512⟩,
     ⟨2602590784, 81, 132774892765552, 729⟩,
     ⟨8003241, 16, 24125827989, 64⟩]
    [(13, 5, 15), (29, 12, 10), (37, 6, 2), (37, 31, 4)] = true := by
  decide +kernel

#print axioms input_92045

theorem input_112326 : check 112326 (0) false
    [⟨21678336, 1, 100939752000, 1⟩,
     ⟨94864, 1, 75108880, 1⟩,
     ⟨2719201, 16, 7432216145, 64⟩]
    [(13, 5, 13), (17, 4, 9), (29, 12, 14), (53, 23, 5)] = true := by
  decide +kernel

#print axioms input_112326

theorem input_116645 : check 116645 (0) false
    [⟨78852020, 49, 707514913300, 343⟩,
     ⟨458219352980, 1985281, 441021638541508700, 2797260929⟩,
     ⟨8065600, 1089, 721873500400, 35937⟩]
    [(13, 5, 12), (17, 13, 10), (29, 12, 4), (53, 23, 13)] = true := by
  decide +kernel

#print axioms input_116645

theorem input_125749 : check 125749 (0) false
    [⟨164441, 100, 10198795261, 1000⟩,
     ⟨444648464, 2401, 15812811001000, 117649⟩,
     ⟨172666691600, 410881, 83615971269298520, 263374721⟩]
    [(29, 12, 6), (29, 17, 8), (37, 6, 11), (41, 9, 4)] = true := by
  decide +kernel

#print axioms input_125749

theorem input_142222 : check 142222 (0) false
    [⟨497025, 4, 875327295, 8⟩,
     ⟨1021441600, 441, 32890521664160, 9261⟩,
     ⟨6400, 9, 204800320, 27⟩]
    [(5, 2, 15), (13, 5, 11), (29, 17, 14), (37, 6, 9)] = true := by
  decide +kernel

#print axioms input_142222

theorem input_182005 : check 182005 (0) false
    [⟨2118645, 1, 3128993025, 1⟩,
     ⟨21805, 9, 483775075, 27⟩,
     ⟨2371600, 9, 6228391400, 27⟩]
    [(13, 5, 11), (17, 4, 9), (17, 13, 15), (41, 9, 3)] = true := by
  decide +kernel

#print axioms input_182005

theorem input_199805 : check 199805 (0) false
    [⟨4915025, 16, 17879083175, 64⟩,
     ⟨16075625, 16, 69365187125, 64⟩,
     ⟨3168400, 441, 313736552200, 9261⟩]
    [(13, 5, 3), (17, 13, 8), (29, 17, 10), (37, 6, 5)] = true := by
  decide +kernel

#print axioms input_199805

theorem input_202742 : check 202742 (0) false
    [⟨198133776, 1225, 7527510860976, 42875⟩,
     ⟨227255625, 2401, 15071064806925, 117649⟩,
     ⟨52628030464, 38025, 12580766157154688, 7414875⟩]
    [(29, 12, 9), (41, 9, 15), (61, 11, 4), (73, 27, 3)] = true := by
  decide +kernel

#print axioms input_202742

theorem input_270805 : check 270805 (0) false
    [⟨86657600, 169, 1173365568400, 2197⟩,
     ⟨4372281, 256, 290065780371, 4096⟩,
     ⟨4553550400, 62001, 2286741294882800, 15438249⟩]
    [(17, 4, 13), (29, 12, 7), (29, 17, 5), (37, 6, 9)] = true := by
  decide +kernel

#print axioms input_270805

theorem input_275286 : check 275286 (0) false
    [⟨1138489, 9, 5424900085, 27⟩,
     ⟨2117025, 1, 3182735385, 1⟩,
     ⟨3705625, 1, 7211633275, 1⟩]
    [(5, 2, 2), (13, 5, 13), (17, 4, 9), (37, 6, 7)] = true := by
  decide +kernel

#print axioms input_275286

theorem input_282613 : check 282613 (0) false
    [⟨10254100, 9, 36654305860, 27⟩,
     ⟨55901982096, 30625, 13836394114275144, 5359375⟩,
     ⟨4864438900, 123201, 4868663687518580, 43243551⟩]
    [(17, 13, 13), (29, 12, 7), (37, 6, 14), (53, 23, 12)] = true := by
  decide +kernel

#print axioms input_282613

theorem input_287246 : check 287246 (0) false
    [⟨968256, 1, 1107846240, 1⟩,
     ⟨2059225, 144, 118749798755, 1728⟩,
     ⟨1329039936, 169, 48580591164000, 2197⟩]
    [(17, 4, 15), (29, 12, 4), (37, 6, 3), (53, 23, 5)] = true := by
  decide +kernel

#print axioms input_287246

theorem input_295222 : check 295222 (0) false
    [⟨16483600, 9, 70315123760, 27⟩,
     ⟨2292494400, 169, 109868561923680, 2197⟩,
     ⟨56514601984, 164025, 26656670170187648, 66430125⟩]
    [(29, 12, 11), (37, 6, 10), (41, 9, 5), (53, 23, 3)] = true := by
  decide +kernel

#print axioms input_295222

theorem input_342205 : check 342205 (0) false
    [⟨158420, 1, 279611300, 1⟩,
     ⟨4805, 1, 47443175, 1⟩,
     ⟨22379218765805, 15295921, 116879354904426422275, 59822347031⟩]
    [(13, 8, 9), (17, 13, 13), (29, 12, 10), (41, 9, 5)] = true := by
  decide +kernel

#print axioms input_342205

theorem input_372742 : check 372742 (0) false
    [⟨5267025, 4, 13890627495, 8⟩,
     ⟨192099600, 289, 4000687281360, 4913⟩,
     ⟨378612549225, 1087849, 550707382153817085, 1134626507⟩]
    [(5, 2, 15), (13, 5, 13), (37, 6, 6), (41, 9, 3)] = true := by
  decide +kernel

#print axioms input_372742

theorem input_392502 : check 392502 (-392502) false
    [⟨5336100, 1, 14826277620, 1⟩,
     ⟨393129, 625, 154549624383, 15625⟩,
     ⟨116281, 25, 3463219529, 125⟩]
    [(7, 4, 3), (17, 6, 9), (23, 5, 11), (41, 24, 12)] = true := by
  decide +kernel

#print axioms input_392502

theorem input_440453 : check 440453 (0) false
    [⟨67389309, 25, 581996535627, 125⟩,
     ⟨44339993060269725, 10740627769, 9546898924492129991196315, 1113126440095853⟩,
     ⟨1882208053887119764, 64087454025, 2583430057473230666353435588, 16224059423698875⟩]
    [(29, 12, 2), (29, 17, 12), (41, 9, 4), (53, 30, 1)] = true := by
  decide +kernel

#print axioms input_440453

theorem input_450079 : check 450079 (-450079) false
    [⟨-130072831, 400, 3443708806097, 8000⟩,
     ⟨-3809468656, 37249, 577732794999332, 7189057⟩,
     ⟨-170034106223692144, 901833223201, 193600812808318739376421876, 856425018579606449⟩]
    [(17, 11, 8), (23, 18, 7), (31, 8, 1), (41, 17, 3)] = true := by
  decide +kernel

#print axioms input_450079

theorem input_473263 : check 473263 (0) false
    [⟨271652962, 9, 4479557343380, 27⟩,
     ⟨96436818, 49, 1050862418460, 343⟩,
     ⟨612661504, 2025, 49807218287008, 91125⟩]
    [(13, 5, 15), (29, 12, 13), (29, 17, 11), (37, 6, 14)] = true := by
  decide +kernel

#print axioms input_473263

theorem input_477581 : check 477581 (0) false
    [⟨311184, 1, 560390520, 1⟩,
     ⟨3417922369, 9216, 552068451320095, 884736⟩,
     ⟨76942597329, 4493557156, 1190558466163332573255, 301221110395304⟩]
    [(5, 3, 14), (29, 12, 12), (29, 17, 6), (37, 6, 5)] = true := by
  decide +kernel

#print axioms input_477581

theorem input_487302 : check 487302 (0) false
    [⟨89038096, 625, 5808807223856, 15625⟩,
     ⟨6313891600, 3969, 588370173610960, 250047⟩,
     ⟨1032353381832613929, 783871183225, 1304897686998278241653845533, 694012110136002125⟩]
    [(17, 4, 3), (29, 12, 5), (41, 9, 9), (97, 22, 11)] = true := by
  decide +kernel

#print axioms input_487302

theorem input_488047 : check 488047 (0) false
    [⟨13565650, 81, 295459081820, 729⟩,
     ⟨2784546, 25, 40984352844, 125⟩,
     ⟨764767232387650, 7649076681, 207554296531530980951380, 668980597443579⟩]
    [(13, 5, 12), (13, 8, 2), (17, 4, 5), (29, 12, 8)] = true := by
  decide +kernel

#print axioms input_488047

theorem input_29274 : check 29274 (0) true
    [⟨-4998, 1, 2039184, 1⟩,
     ⟨-6027, 1, 2223963, 1⟩,
     ⟨156282, 1, 60688656, 1⟩,
     ⟨-1926688218, 66049, 7127347971744, 16974593⟩]
    [(5, 0, 60), (5, 1, 22), (11, 0, 37), (11, 1, 19), (13, 1, 59), (19, 1, 18)] = true := by
  decide +kernel

#print axioms input_29274

theorem input_46274 : check 46274 (0) true
    [⟨46818, 1, 1539792, 1⟩,
     ⟨-37026, 1, 5340720, 1⟩,
     ⟨-28224, 1, 6160560, 1⟩,
     ⟨-4802, 1, 3189312, 1⟩]
    [(3, 1, 34), (5, 0, 36), (13, 0, 46), (13, 1, 23), (19, 0, 21), (19, 1, 47)] = true := by
  decide +kernel

#print axioms input_46274

theorem input_46754 : check 46754 (0) true
    [⟨-18818, 1, 5871216, 1⟩,
     ⟨-13968, 49, 270753384, 343⟩,
     ⟨-28322, 1, 6260352, 1⟩,
     ⟨-1354896, 625, 33976952808, 15625⟩]
    [(3, 1, 22), (11, 0, 41), (11, 1, 23), (13, 0, 30), (17, 1, 44), (19, 0, 35)] = true := by
  decide +kernel

#print axioms input_46754

theorem input_57715 : check 57715 (0) true
    [⟨-37485, 1, 8496600, 1⟩,
     ⟨91035, 1, 21241500, 1⟩,
     ⟨-56644, 1, 2633946, 1⟩,
     ⟨-19600, 1, 7599900, 1⟩]
    [(3, 1, 15), (11, 0, 57), (11, 1, 19), (13, 0, 6), (19, 0, 55), (19, 1, 58)] = true := by
  decide +kernel

#print axioms input_57715

theorem input_328321 : check 328321 (0) true
    [⟨800513, 1, 653218608, 1⟩,
     ⟨-281232, 1, 89845812, 1⟩,
     ⟨13889953, 1, 51752317848, 1⟩,
     ⟨64841553, 64, 493955746137, 512⟩]
    [(5, 0, 60), (5, 1, 30), (11, 1, 23), (13, 0, 2), (19, 0, 17), (29, 1, 31)] = true := by
  decide +kernel

#print axioms input_328321

theorem input_330881 : check 330881 (0) true
    [⟨-3681, 1, 20073720, 1⟩,
     ⟨-86544400, 289, 378359511420, 4913⟩,
     ⟨-263169, 1, 102887280, 1⟩,
     ⟨-370765741640239758400, 1173417425342761, 2218938482319979433200266368520, 40195626293670265094741⟩]
    [(7, 1, 28), (11, 0, 49), (13, 0, 14), (13, 1, 55), (19, 1, 10), (29, 1, 54)] = true := by
  decide +kernel

#print axioms input_330881

theorem input_377122 : check 377122 (0) true
    [⟨-270400, 1, 136696560, 1⟩,
     ⟨-72114064, 625, 1905591195816, 15625⟩,
     ⟨467909586, 1225, 1606980862416, 42875⟩,
     ⟨17020840033, 20736, 1972365273533935, 2985984⟩]
    [(11, 1, 11), (13, 1, 7), (17, 0, 50), (17, 1, 25), (19, 0, 47), (29, 1, 6)] = true := by
  decide +kernel

#print axioms input_377122

end A062694.Points
