/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.LinkInvariants.SmoothApproximation.Approximation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox
open Set Function Filter Topology

section Index

variable {C E : Type*} {n : ℕ} [NeZero n]

def vertexIndex (n : ℕ) [NeZero n] (k : ℤ) : Fin n :=
  ⟨(k % n).toNat, (Int.toNat_lt (Int.emod_nonneg k (show (0 : ℤ) < n by exact_mod_cast NeZero.pos n).ne')).mpr
    (Int.emod_lt_of_pos _ (show (0 : ℤ) < n by exact_mod_cast NeZero.pos n))⟩

def repeatVertices (v : Fin n → E) (k : ℤ) : E := v (vertexIndex n k)

theorem vertexIndex_val (n : ℕ) [NeZero n] (k : ℤ) :
    ((vertexIndex n k).val : ℤ) = k % n :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (show (0 : ℤ) < n by exact_mod_cast NeZero.pos n).ne')

@[simp] theorem vertexIndex_coe (k : Fin n) : vertexIndex n (k.val : ℤ) = k := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [vertexIndex_val, Int.emod_eq_of_lt (by positivity) (Int.ofNat_lt.mpr k.isLt)]

theorem vertexIndex_succ (k : Fin n) :
    vertexIndex n (k.val + 1 : ℤ) = k + 1 := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [vertexIndex_val, Fin.val_add, Fin.val_one', Nat.add_mod_mod, Int.natCast_emod,
    Int.natCast_add, Int.natCast_one]

theorem periodic_repeatVertices (v : Fin n → E) :
    Periodic (repeatVertices v) (n : ℤ) := by
  intro k
  have he : vertexIndex n (k + n) = vertexIndex n k := by
    apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [vertexIndex_val, vertexIndex_val, Int.add_emod_right]
  exact congrArg v he

theorem periodic_vertexIndex {v : ℤ → E} (h : Periodic v (n : ℤ)) (k : ℤ) :
    v (vertexIndex n k).val = v k := by
  rw [vertexIndex_val, Int.emod_def, mul_comm]
  simpa only [Int.cast_id] using h.sub_int_mul_eq (x := k) (k / (n : ℤ))

end Index

variable {C E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} [NeZero n] {f : ℝ → E} {v : Fin n → E}

def NearbyFin (f : ℝ → E) {n : ℕ} (v : Fin n → E) : Prop :=
  ∀ k, ‖v k - f (grid n k.val)‖ ≤ (1 / (n : ℝ)) ^ 2

def polygonFin (v : Fin n → E) : ℝ → E := polygon (repeatVertices v) n

def deformFin (f : ℝ → E) (v : Fin n → E) : ℝ → ℝ → E :=
  deformTo f n (repeatVertices v)

omit [NormedSpace ℝ E] in
theorem NearbyFin.nearby (h : NearbyFin f v) (hf : Periodic f 1) :
    Nearby f n (repeatVertices v) := by
  intro k
  have he := periodic_vertexIndex (periodic_samples hf n) k
  unfold samples at he
  specialize h (vertexIndex n k)
  rw [he] at h
  exact h

theorem continuous_polygonFin (v : Fin n → E) : Continuous (polygonFin v) :=
  continuous_polygon _ _

theorem periodic_polygonFin (v : Fin n → E) : Periodic (polygonFin v) 1 :=
  periodic_polygon (periodic_repeatVertices v)

theorem continuous_deformFin (hf : Continuous f) (v : Fin n → E) :
    Continuous (fun p : ℝ × ℝ => deformFin f v p.1 p.2) :=
  continuous_deformTo hf n _

theorem periodic_deformFin (hf : Periodic f 1) (v : Fin n → E) (u : ℝ) :
    Periodic (deformFin f v u) 1 :=
  periodic_deformTo hf (periodic_repeatVertices v) u

@[simp] theorem deformFin_zero (f : ℝ → E) (v : Fin n → E) : deformFin f v 0 = f :=
  deformTo_zero _ _ _

@[simp] theorem deformFin_one (f : ℝ → E) (v : Fin n → E) : deformFin f v 1 = polygonFin v :=
  deformTo_one _ _ _

theorem polygonFin_grid (v : Fin n → E) (k : Fin n) :
    polygonFin v (grid n k.val) = v k := by
  rw [polygonFin, polygon_grid _ (NeZero.pos n), repeatVertices, vertexIndex_coe]

theorem polygonFin_edge (v : Fin n → E) (k : Fin n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    polygonFin v (((k.val : ℝ) + u) / n) = blend (v k) (v (k + 1)) u := by
  have he := polygon_edge (repeatVertices v) (NeZero.pos n) (k.val : ℤ) hu
  simpa only [polygonFin, repeatVertices, vertexIndex_coe, vertexIndex_succ, Int.cast_natCast] using he

theorem polygonFin_cover (v : Fin n → E) (t : ℝ) :
    ∃ k : Fin n, ∃ u ∈ Ico (0 : ℝ) 1, polygonFin v t = blend (v k) (v (k + 1)) u := by
  let k := cell n t
  have he : vertexIndex n (k + 1) = vertexIndex n k + 1 := by
    rw [← vertexIndex_succ, vertexIndex_val]
    apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [vertexIndex_val, vertexIndex_val, Int.emod_add_emod]
  exact ⟨vertexIndex n k, Int.fract (n * t),
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    congrArg (fun j => blend (v (vertexIndex n k)) (v j) (Int.fract (n * t))) he⟩

theorem edge_parameter_unique {k l : Fin n} {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) {m : ℤ}
    (he : ((k.val : ℝ) + s) / n = ((l.val : ℝ) + t) / n + m) :
    k = l ∧ s = t := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he' : (k.val : ℝ) + s = (l.val : ℝ) + t + ((m * (n : ℤ) : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_natCast]
    field_simp at he
    linarith
  have aux (j : Fin n) (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) :
      ⌊(j.val : ℝ) + u⌋ = (j.val : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    exact ⟨le_add_of_nonneg_right hu.1, add_lt_add_right hu.2 _⟩
  have eq := congrArg (Int.floor : ℝ → ℤ) he'
  rw [aux k s hs, Int.floor_add_intCast, aux l t ht] at eq
  have eq' := congrArg (Int.cast : ℤ → ℝ) eq
  rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast] at eq'
  have hk := (periodic_repeatVertices (n := n) id).int_mul m (l.val : ℤ)
  rw [Int.cast_id, ← eq, repeatVertices, repeatVertices, vertexIndex_coe, vertexIndex_coe] at hk
  exact ⟨hk, by linarith only [he', eq']⟩

theorem polygonFin_edge_injective {w : C → Fin n → E}
    (h : Embedded (fun i => polygonFin (w i)))
    {i j : C} {k l : Fin n} {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1)
    (he : blend (w i k) (w i (k + 1)) s = blend (w j l) (w j (l + 1)) t) :
    i = j ∧ k = l ∧ s = t := by
  rw [← polygonFin_edge (w i) k (Ico_subset_Icc_self hs),
    ← polygonFin_edge (w j) l (Ico_subset_Icc_self ht)] at he
  obtain ⟨hij, _, hm⟩ := h i j _ _ he
  exact ⟨hij, edge_parameter_unique hs ht hm⟩

namespace C1Link

omit [NeZero n] in
theorem eventually_embeddedFin [Finite C] (L : C1Link C E) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v : C → Fin n → E,
      (∀ c, NearbyFin (L.curve c) (v c)) →
      ∀ u ∈ Icc (0 : ℝ) 1, Embedded (fun i => deformFin (L.curve i) (v i) u) := by
  filter_upwards [L.eventually_embeddedTo] with n hn inst v hv
  exact hn (fun i => repeatVertices (v i)) (fun _ => periodic_repeatVertices _)
    (fun i => (hv i).nearby (L.periodic i))

end C1Link

end LeanK6.Divisibility.LinkApprox
