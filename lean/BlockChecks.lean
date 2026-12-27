import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic

/-!
# Finite matrix certificates for A062694

The input to each rank bound is an integral factorization reducing to the
displayed evaluation block. The arithmetic interpretation of the factors
and the coordinates on the curves are justified separately in docs/blocks.md.
Regenerate this file with tools/lean_blocks.py.
-/

namespace A062694
open Matrix

abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) (ZMod 2)

theorem cut_bound {k d : ℕ} (L : Matrix (Fin k) (Fin d) ℤ)
    (H : Matrix (Fin d) (Fin k) ℤ) (C : Mat k)
    (cert : C * (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = 1) : k ≤ d := by
  have h : (L * H).det ≠ 0 := by
    intro he
    have ht := congrArg Matrix.det cert
    rw [det_mul, ← RingHom.map_det, he, map_zero, mul_zero, det_one] at ht
    exact zero_ne_one ht
  have h' := Matrix.rank_of_det_ne_zero h
  rw [Fintype.card_fin] at h'
  exact h' ▸ (Matrix.rank_mul_le_left L H).trans L.rank_le_width

def dot_eq {k : ℕ} (X : Mat k) (i j : Fin k) : Bool :=
  decide (X i j = if i = j then 1 else 0)

theorem cert_of_dot {k : ℕ} (X : Mat k)
    (h : ∀ i j : Fin k, dot_eq X i j = true) : X = 1 := by
  apply Matrix.ext
  intro i j
  simpa only [dot_eq, Matrix.one_apply, decide_eq_true_eq] using h i j

#print axioms cut_bound
set_option maxHeartbeats 4000000

def B42486 : Mat 4 :=
  !![0, 1, 1, 1;
     1, 1, 0, 0;
     1, 1, 1, 0;
     0, 0, 0, 1]

def C42486 : Mat 4 :=
  !![1, 0, 1, 1;
     1, 1, 1, 1;
     0, 1, 1, 0;
     0, 0, 0, 1]

theorem inverse_42486 : C42486 * B42486 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_42486 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B42486) :
    3 ≤ r := by
  have h := cut_bound L H C42486 (by rw [input, inverse_42486])
  omega

#print axioms bound_42486

def B68839 : Mat 4 :=
  !![0, 1, 0, 1;
     0, 0, 1, 0;
     0, 0, 0, 1;
     1, 1, 0, 1]

def C68839 : Mat 4 :=
  !![1, 0, 0, 1;
     1, 0, 1, 0;
     0, 1, 0, 0;
     0, 0, 1, 0]

theorem inverse_68839 : C68839 * B68839 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_68839 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B68839) :
    3 ≤ r := by
  have h := cut_bound L H C68839 (by rw [input, inverse_68839])
  omega

#print axioms bound_68839

def B80189 : Mat 4 :=
  !![1, 1, 0, 1;
     0, 0, 0, 1;
     0, 1, 0, 0;
     1, 1, 1, 1]

def C80189 : Mat 4 :=
  !![1, 1, 1, 0;
     0, 0, 1, 0;
     1, 0, 0, 1;
     0, 1, 0, 0]

theorem inverse_80189 : C80189 * B80189 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_80189 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B80189) :
    3 ≤ r := by
  have h := cut_bound L H C80189 (by rw [input, inverse_80189])
  omega

#print axioms bound_80189

def B82205 : Mat 4 :=
  !![1, 1, 0, 1;
     1, 0, 0, 1;
     1, 1, 1, 0;
     1, 0, 0, 0]

def C82205 : Mat 4 :=
  !![0, 0, 0, 1;
     1, 1, 0, 0;
     1, 1, 1, 1;
     0, 1, 0, 1]

theorem inverse_82205 : C82205 * B82205 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_82205 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B82205) :
    3 ≤ r := by
  have h := cut_bound L H C82205 (by rw [input, inverse_82205])
  omega

#print axioms bound_82205

def B83845 : Mat 4 :=
  !![1, 1, 1, 1;
     1, 0, 0, 1;
     0, 0, 0, 1;
     0, 1, 0, 1]

def C83845 : Mat 4 :=
  !![0, 1, 1, 0;
     0, 0, 1, 1;
     1, 1, 1, 1;
     0, 0, 1, 0]

theorem inverse_83845 : C83845 * B83845 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_83845 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B83845) :
    3 ≤ r := by
  have h := cut_bound L H C83845 (by rw [input, inverse_83845])
  omega

#print axioms bound_83845

def B88502 : Mat 4 :=
  !![1, 1, 1, 1;
     0, 0, 0, 1;
     1, 0, 0, 1;
     1, 0, 1, 1]

def C88502 : Mat 4 :=
  !![0, 1, 1, 0;
     1, 0, 0, 1;
     0, 0, 1, 1;
     0, 1, 0, 0]

theorem inverse_88502 : C88502 * B88502 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_88502 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B88502) :
    3 ≤ r := by
  have h := cut_bound L H C88502 (by rw [input, inverse_88502])
  omega

#print axioms bound_88502

def B92045 : Mat 4 :=
  !![1, 1, 1, 1;
     0, 1, 0, 1;
     0, 1, 0, 0;
     0, 0, 1, 0]

def C92045 : Mat 4 :=
  !![1, 1, 0, 1;
     0, 0, 1, 0;
     0, 0, 0, 1;
     0, 1, 1, 0]

theorem inverse_92045 : C92045 * B92045 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_92045 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B92045) :
    3 ≤ r := by
  have h := cut_bound L H C92045 (by rw [input, inverse_92045])
  omega

#print axioms bound_92045

def B112326 : Mat 4 :=
  !![1, 0, 1, 1;
     1, 0, 0, 1;
     0, 1, 1, 1;
     1, 0, 1, 0]

def C112326 : Mat 4 :=
  !![1, 1, 0, 1;
     0, 1, 1, 1;
     1, 1, 0, 0;
     1, 0, 0, 1]

theorem inverse_112326 : C112326 * B112326 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_112326 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B112326) :
    3 ≤ r := by
  have h := cut_bound L H C112326 (by rw [input, inverse_112326])
  omega

#print axioms bound_112326

def B116645 : Mat 4 :=
  !![0, 0, 1, 1;
     0, 1, 0, 1;
     0, 0, 1, 0;
     1, 0, 1, 1]

def C116645 : Mat 4 :=
  !![1, 0, 0, 1;
     1, 1, 1, 0;
     0, 0, 1, 0;
     1, 0, 1, 0]

theorem inverse_116645 : C116645 * B116645 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_116645 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B116645) :
    3 ≤ r := by
  have h := cut_bound L H C116645 (by rw [input, inverse_116645])
  omega

#print axioms bound_116645

def B125749 : Mat 4 :=
  !![0, 1, 1, 0;
     0, 0, 0, 1;
     1, 1, 0, 1;
     0, 0, 1, 0]

def C125749 : Mat 4 :=
  !![1, 1, 1, 1;
     1, 0, 0, 1;
     0, 0, 0, 1;
     0, 1, 0, 0]

theorem inverse_125749 : C125749 * B125749 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_125749 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B125749) :
    3 ≤ r := by
  have h := cut_bound L H C125749 (by rw [input, inverse_125749])
  omega

#print axioms bound_125749

def B142222 : Mat 4 :=
  !![1, 1, 1, 1;
     1, 1, 0, 1;
     0, 1, 1, 1;
     1, 0, 0, 1]

def C142222 : Mat 4 :=
  !![1, 0, 1, 0;
     0, 1, 0, 1;
     1, 1, 0, 0;
     1, 0, 1, 1]

theorem inverse_142222 : C142222 * B142222 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_142222 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B142222) :
    3 ≤ r := by
  have h := cut_bound L H C142222 (by rw [input, inverse_142222])
  omega

#print axioms bound_142222

def B182005 : Mat 4 :=
  !![1, 1, 0, 1;
     1, 0, 0, 1;
     1, 1, 1, 1;
     1, 1, 0, 0]

def C182005 : Mat 4 :=
  !![1, 1, 0, 1;
     1, 1, 0, 0;
     1, 0, 1, 0;
     1, 0, 0, 1]

theorem inverse_182005 : C182005 * B182005 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_182005 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B182005) :
    3 ≤ r := by
  have h := cut_bound L H C182005 (by rw [input, inverse_182005])
  omega

#print axioms bound_182005

def B199805 : Mat 4 :=
  !![1, 1, 0, 0;
     0, 0, 0, 1;
     0, 1, 0, 1;
     1, 0, 1, 0]

def C199805 : Mat 4 :=
  !![1, 1, 1, 0;
     0, 1, 1, 0;
     1, 1, 1, 1;
     0, 1, 0, 0]

theorem inverse_199805 : C199805 * B199805 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_199805 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B199805) :
    3 ≤ r := by
  have h := cut_bound L H C199805 (by rw [input, inverse_199805])
  omega

#print axioms bound_199805

def B202742 : Mat 4 :=
  !![1, 0, 0, 1;
     1, 1, 1, 1;
     0, 0, 1, 0;
     1, 1, 0, 0]

def C202742 : Mat 4 :=
  !![1, 1, 1, 1;
     1, 1, 1, 0;
     0, 0, 1, 0;
     0, 1, 1, 1]

theorem inverse_202742 : C202742 * B202742 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_202742 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B202742) :
    3 ≤ r := by
  have h := cut_bound L H C202742 (by rw [input, inverse_202742])
  omega

#print axioms bound_202742

def B270805 : Mat 4 :=
  !![1, 0, 1, 1;
     1, 1, 1, 0;
     1, 0, 1, 0;
     1, 0, 0, 1]

def C270805 : Mat 4 :=
  !![1, 0, 1, 1;
     0, 1, 1, 0;
     1, 0, 0, 1;
     1, 0, 1, 0]

theorem inverse_270805 : C270805 * B270805 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_270805 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B270805) :
    3 ≤ r := by
  have h := cut_bound L H C270805 (by rw [input, inverse_270805])
  omega

#print axioms bound_270805

def B275286 : Mat 4 :=
  !![0, 1, 0, 0;
     1, 0, 1, 1;
     1, 0, 0, 1;
     1, 1, 1, 0]

def C275286 : Mat 4 :=
  !![1, 1, 1, 1;
     1, 0, 0, 0;
     0, 1, 1, 0;
     1, 1, 0, 1]

theorem inverse_275286 : C275286 * B275286 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_275286 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B275286) :
    3 ≤ r := by
  have h := cut_bound L H C275286 (by rw [input, inverse_275286])
  omega

#print axioms bound_275286

def B282613 : Mat 4 :=
  !![1, 0, 1, 1;
     1, 1, 1, 0;
     0, 1, 1, 1;
     0, 0, 1, 1]

def C282613 : Mat 4 :=
  !![1, 0, 0, 1;
     0, 0, 1, 1;
     1, 1, 1, 0;
     1, 1, 1, 1]

theorem inverse_282613 : C282613 * B282613 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_282613 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B282613) :
    3 ≤ r := by
  have h := cut_bound L H C282613 (by rw [input, inverse_282613])
  omega

#print axioms bound_282613

def B287246 : Mat 4 :=
  !![1, 1, 1, 1;
     0, 0, 1, 0;
     1, 1, 0, 0;
     1, 0, 1, 0]

def C287246 : Mat 4 :=
  !![0, 1, 0, 1;
     0, 1, 1, 1;
     0, 1, 0, 0;
     1, 1, 1, 0]

theorem inverse_287246 : C287246 * B287246 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_287246 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B287246) :
    3 ≤ r := by
  have h := cut_bound L H C287246 (by rw [input, inverse_287246])
  omega

#print axioms bound_287246

def B295222 : Mat 4 :=
  !![1, 1, 0, 1;
     0, 1, 0, 1;
     1, 0, 1, 0;
     1, 1, 0, 0]

def C295222 : Mat 4 :=
  !![1, 1, 0, 0;
     1, 1, 0, 1;
     1, 1, 1, 0;
     1, 0, 0, 1]

theorem inverse_295222 : C295222 * B295222 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_295222 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B295222) :
    3 ≤ r := by
  have h := cut_bound L H C295222 (by rw [input, inverse_295222])
  omega

#print axioms bound_295222

def B342205 : Mat 4 :=
  !![1, 0, 0, 1;
     1, 0, 1, 1;
     0, 1, 0, 1;
     1, 0, 1, 0]

def C342205 : Mat 4 :=
  !![1, 1, 0, 1;
     0, 1, 1, 1;
     1, 1, 0, 0;
     0, 1, 0, 1]

theorem inverse_342205 : C342205 * B342205 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_342205 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B342205) :
    3 ≤ r := by
  have h := cut_bound L H C342205 (by rw [input, inverse_342205])
  omega

#print axioms bound_342205

def B372742 : Mat 4 :=
  !![1, 1, 1, 1;
     1, 0, 1, 1;
     0, 1, 1, 0;
     1, 1, 0, 0]

def C372742 : Mat 4 :=
  !![1, 1, 0, 1;
     1, 1, 0, 0;
     1, 1, 1, 0;
     0, 1, 1, 1]

theorem inverse_372742 : C372742 * B372742 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_372742 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B372742) :
    3 ≤ r := by
  have h := cut_bound L H C372742 (by rw [input, inverse_372742])
  omega

#print axioms bound_372742

def B392502 : Mat 4 :=
  !![1, 1, 0, 0;
     1, 0, 0, 1;
     1, 1, 0, 1;
     0, 0, 1, 1]

def C392502 : Mat 4 :=
  !![1, 1, 1, 0;
     0, 1, 1, 0;
     1, 0, 1, 1;
     1, 0, 1, 0]

theorem inverse_392502 : C392502 * B392502 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_392502 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B392502) :
    3 ≤ r := by
  have h := cut_bound L H C392502 (by rw [input, inverse_392502])
  omega

#print axioms bound_392502

def B440453 : Mat 4 :=
  !![0, 1, 0, 0;
     0, 0, 1, 1;
     0, 0, 1, 0;
     1, 0, 0, 0]

def C440453 : Mat 4 :=
  !![0, 0, 0, 1;
     1, 0, 0, 0;
     0, 0, 1, 0;
     0, 1, 1, 0]

theorem inverse_440453 : C440453 * B440453 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_440453 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B440453) :
    3 ≤ r := by
  have h := cut_bound L H C440453 (by rw [input, inverse_440453])
  omega

#print axioms bound_440453

def B450079 : Mat 4 :=
  !![0, 0, 0, 1;
     1, 1, 1, 0;
     1, 0, 0, 0;
     1, 1, 0, 0]

def C450079 : Mat 4 :=
  !![0, 0, 1, 0;
     0, 0, 1, 1;
     0, 1, 0, 1;
     1, 0, 0, 0]

theorem inverse_450079 : C450079 * B450079 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_450079 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B450079) :
    3 ≤ r := by
  have h := cut_bound L H C450079 (by rw [input, inverse_450079])
  omega

#print axioms bound_450079

def B473263 : Mat 4 :=
  !![1, 1, 1, 1;
     1, 0, 1, 1;
     1, 1, 0, 1;
     0, 1, 1, 1]

def C473263 : Mat 4 :=
  !![1, 0, 0, 1;
     1, 1, 0, 0;
     1, 0, 1, 0;
     0, 1, 1, 1]

theorem inverse_473263 : C473263 * B473263 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_473263 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B473263) :
    3 ≤ r := by
  have h := cut_bound L H C473263 (by rw [input, inverse_473263])
  omega

#print axioms bound_473263

def B477581 : Mat 4 :=
  !![0, 1, 1, 1;
     0, 0, 1, 1;
     0, 1, 1, 0;
     1, 0, 1, 0]

def C477581 : Mat 4 :=
  !![1, 1, 1, 1;
     1, 1, 0, 0;
     1, 1, 1, 0;
     1, 0, 1, 0]

theorem inverse_477581 : C477581 * B477581 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_477581 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B477581) :
    3 ≤ r := by
  have h := cut_bound L H C477581 (by rw [input, inverse_477581])
  omega

#print axioms bound_477581

def B487302 : Mat 4 :=
  !![1, 1, 0, 0;
     1, 0, 1, 0;
     1, 0, 0, 1;
     1, 1, 0, 1]

def C487302 : Mat 4 :=
  !![1, 0, 1, 1;
     0, 0, 1, 1;
     1, 1, 1, 1;
     1, 0, 0, 1]

theorem inverse_487302 : C487302 * B487302 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_487302 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B487302) :
    3 ≤ r := by
  have h := cut_bound L H C487302 (by rw [input, inverse_487302])
  omega

#print axioms bound_487302

def B488047 : Mat 4 :=
  !![0, 0, 1, 1;
     0, 1, 0, 0;
     1, 0, 1, 0;
     0, 0, 0, 1]

def C488047 : Mat 4 :=
  !![1, 0, 1, 1;
     0, 1, 0, 0;
     1, 0, 0, 1;
     0, 0, 0, 1]

theorem inverse_488047 : C488047 * B488047 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_488047 (r : ℕ) (L : Matrix (Fin 4) (Fin (r + 1)) ℤ)
    (H : Matrix (Fin (r + 1)) (Fin 4) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B488047) :
    3 ≤ r := by
  have h := cut_bound L H C488047 (by rw [input, inverse_488047])
  omega

#print axioms bound_488047

def B29274 : Mat 6 :=
  !![0, 0, 1, 1, 1, 1;
     0, 1, 1, 0, 1, 0;
     1, 0, 1, 0, 0, 1;
     1, 1, 0, 0, 1, 0;
     1, 1, 0, 1, 1, 1;
     0, 1, 0, 0, 1, 0]

def C29274 : Mat 6 :=
  !![0, 0, 0, 1, 0, 1;
     1, 1, 0, 1, 1, 0;
     0, 1, 0, 0, 0, 1;
     0, 1, 1, 0, 1, 0;
     1, 1, 0, 1, 1, 1;
     0, 1, 1, 1, 0, 0]

theorem inverse_29274 : C29274 * B29274 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_29274 (r : ℕ) (L : Matrix (Fin 6) (Fin (r + 2)) ℤ)
    (H : Matrix (Fin (r + 2)) (Fin 6) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B29274) :
    4 ≤ r := by
  have h := cut_bound L H C29274 (by rw [input, inverse_29274])
  omega

#print axioms bound_29274

def B46274 : Mat 6 :=
  !![0, 1, 0, 0, 0, 1;
     0, 0, 1, 0, 0, 1;
     0, 1, 1, 1, 0, 1;
     1, 1, 1, 0, 1, 0;
     1, 0, 1, 0, 1, 0;
     1, 1, 1, 1, 0, 1]

def C46274 : Mat 6 :=
  !![0, 0, 1, 0, 0, 1;
     0, 0, 0, 1, 1, 0;
     1, 1, 0, 1, 1, 0;
     0, 1, 1, 1, 1, 0;
     1, 1, 1, 1, 0, 1;
     1, 0, 0, 1, 1, 0]

theorem inverse_46274 : C46274 * B46274 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_46274 (r : ℕ) (L : Matrix (Fin 6) (Fin (r + 2)) ℤ)
    (H : Matrix (Fin (r + 2)) (Fin 6) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B46274) :
    4 ≤ r := by
  have h := cut_bound L H C46274 (by rw [input, inverse_46274])
  omega

#print axioms bound_46274

def B46754 : Mat 6 :=
  !![0, 1, 1, 0, 1, 0;
     1, 0, 0, 1, 0, 1;
     1, 1, 1, 0, 1, 0;
     0, 1, 1, 1, 1, 0;
     0, 0, 1, 1, 0, 1;
     1, 1, 0, 0, 0, 1]

def C46754 : Mat 6 :=
  !![1, 0, 1, 0, 0, 0;
     1, 1, 0, 1, 0, 1;
     1, 1, 1, 0, 1, 0;
     1, 0, 0, 1, 0, 0;
     1, 0, 1, 1, 1, 1;
     0, 1, 1, 1, 0, 0]

theorem inverse_46754 : C46754 * B46754 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_46754 (r : ℕ) (L : Matrix (Fin 6) (Fin (r + 2)) ℤ)
    (H : Matrix (Fin (r + 2)) (Fin 6) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B46754) :
    4 ≤ r := by
  have h := cut_bound L H C46754 (by rw [input, inverse_46754])
  omega

#print axioms bound_46754

def B57715 : Mat 6 :=
  !![1, 1, 1, 1, 0, 0;
     1, 0, 0, 1, 1, 1;
     1, 1, 0, 0, 1, 0;
     0, 1, 1, 0, 0, 0;
     1, 1, 1, 0, 1, 1;
     0, 1, 0, 1, 1, 1]

def C57715 : Mat 6 :=
  !![1, 1, 0, 0, 1, 0;
     1, 0, 0, 0, 1, 1;
     1, 0, 0, 1, 1, 1;
     0, 1, 0, 1, 1, 0;
     0, 1, 1, 0, 0, 1;
     1, 0, 1, 1, 0, 1]

theorem inverse_57715 : C57715 * B57715 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_57715 (r : ℕ) (L : Matrix (Fin 6) (Fin (r + 2)) ℤ)
    (H : Matrix (Fin (r + 2)) (Fin 6) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B57715) :
    4 ≤ r := by
  have h := cut_bound L H C57715 (by rw [input, inverse_57715])
  omega

#print axioms bound_57715

def B328321 : Mat 6 :=
  !![0, 0, 1, 1, 1, 1;
     0, 1, 1, 1, 1, 0;
     1, 1, 1, 0, 1, 0;
     0, 1, 0, 0, 0, 0;
     1, 0, 0, 0, 1, 0;
     1, 1, 1, 1, 1, 0]

def C328321 : Mat 6 :=
  !![0, 1, 0, 0, 0, 1;
     0, 0, 0, 1, 0, 0;
     0, 0, 1, 1, 1, 0;
     0, 0, 1, 0, 0, 1;
     0, 1, 0, 0, 1, 1;
     1, 1, 0, 1, 0, 0]

theorem inverse_328321 : C328321 * B328321 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_328321 (r : ℕ) (L : Matrix (Fin 6) (Fin (r + 2)) ℤ)
    (H : Matrix (Fin (r + 2)) (Fin 6) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B328321) :
    4 ≤ r := by
  have h := cut_bound L H C328321 (by rw [input, inverse_328321])
  omega

#print axioms bound_328321

def B330881 : Mat 6 :=
  !![0, 0, 1, 1, 1, 0;
     1, 0, 0, 0, 1, 1;
     0, 1, 1, 1, 0, 0;
     1, 1, 1, 0, 1, 1;
     0, 1, 0, 1, 0, 0;
     0, 1, 1, 0, 1, 1]

def C330881 : Mat 6 :=
  !![0, 0, 0, 1, 0, 1;
     0, 1, 1, 1, 1, 0;
     0, 0, 1, 0, 1, 0;
     0, 1, 1, 1, 0, 0;
     1, 1, 0, 1, 1, 0;
     1, 0, 0, 0, 1, 1]

theorem inverse_330881 : C330881 * B330881 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_330881 (r : ℕ) (L : Matrix (Fin 6) (Fin (r + 2)) ℤ)
    (H : Matrix (Fin (r + 2)) (Fin 6) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B330881) :
    4 ≤ r := by
  have h := cut_bound L H C330881 (by rw [input, inverse_330881])
  omega

#print axioms bound_330881

def B377122 : Mat 6 :=
  !![1, 1, 0, 1, 0, 0;
     1, 1, 1, 0, 0, 0;
     0, 1, 0, 0, 1, 1;
     1, 0, 0, 1, 1, 0;
     1, 1, 1, 1, 0, 1;
     0, 1, 1, 0, 0, 0]

def C377122 : Mat 6 :=
  !![0, 1, 0, 0, 0, 1;
     0, 0, 1, 1, 1, 1;
     0, 0, 1, 1, 1, 0;
     1, 1, 1, 1, 1, 0;
     1, 0, 1, 0, 1, 1;
     1, 0, 1, 1, 0, 0]

theorem inverse_377122 : C377122 * B377122 = 1 := by
  apply cert_of_dot
  decide +kernel

theorem bound_377122 (r : ℕ) (L : Matrix (Fin 6) (Fin (r + 2)) ℤ)
    (H : Matrix (Fin (r + 2)) (Fin 6) ℤ)
    (input : (Int.castRingHom (ZMod 2)).mapMatrix (L * H) = B377122) :
    4 ≤ r := by
  have h := cut_bound L H C377122 (by rw [input, inverse_377122])
  omega

#print axioms bound_377122

end A062694
