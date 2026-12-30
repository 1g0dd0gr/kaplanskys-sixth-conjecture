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

public import LeanK6.Rigidity.Cohomology.Sphere.PuncturedSecant

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval

namespace FramedMotion

variable {m : ℕ} {x y z : Ordered m} {f g : Ambient}

def Pushed (f : Ambient) (a : Path x y) : Prop :=
  ∃ F : I → Ambient, F 0 = 1 ∧ F 1 = f ∧ Track x a F

namespace Pushed

variable {a b : Path x y}

theorem disk (A : DiskIsotopy x y) : Pushed (A.sphere 1) A.trail :=
  ⟨A.sphere,Homeomorph.ext A.sphere_start,rfl,disk_track A⟩

theorem refl (x : Ordered m) : Pushed 1 (Path.refl x) :=
  ⟨fun _ => 1,rfl,rfl,Track.of_const (AffineAt.refl _)⟩

theorem finish (h : Pushed f a) : AffineAt x y f := by
  obtain ⟨F,_,rfl,k⟩ := h
  exact a.target ▸ k.at_time 1

theorem reindex (h : Pushed f a) (π : Perm m) :
    Pushed f (a.map (relabel π).continuous) := by
  obtain ⟨F,hF,rfl,k⟩ := h
  exact ⟨F,hF,rfl,k.reindex π⟩

theorem trans {c : Path y z} (h : Pushed f a) (k : Pushed g c) :
    Pushed (g*f) (a.trans c) := by
  have hx := h.finish
  obtain ⟨F,hF,rfl,H⟩ := h
  obtain ⟨G,hG,rfl,K⟩ := k
  have e : F 1 = G 0 * F 1 := by rw [hG,one_mul]
  exact ⟨chain F (fun t => G t * F 1),(chain_zero _ _).trans hF,chain_one _ _,
    H.chain_track (b := c) (K.before hx) e⟩

theorem inverse (h : Pushed f a) : Pushed f⁻¹ a.symm := by
  have hx := h.finish.inverse
  obtain ⟨F,hF,rfl,H⟩ := h
  refine ⟨fun t => F (unitInterval.symm t) * (F 1)⁻¹,?_,?_,
    (H.pull unitInterval.continuous_symm).before hx⟩
  · simp only [unitInterval.symm_zero,mul_inv_cancel]
  simp only [unitInterval.symm_one,hF,one_mul]

theorem pathCast {w u : Ordered m} (h : Pushed f a) (hx : w = x) (hy : u = y) :
    Pushed f (a.cast hx hy) := by
  subst w
  subst u
  exact h

theorem null_of_relative (hm : 3 ≤ m) {c : Path x x} (hc : Pushed f c)
    (H : Relative x x f 1) :
    (c.map (affine m).continuous).Homotopic (Path.refl _) := by
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨F,hF,rfl,h⟩ := hc
    obtain ⟨G,hg,hG,k⟩ := H
    have A := h.chain_track (a := c) (b := Path.refl x) k hg.symm
    have z := Punctured.restore_null _ (Punctured.secant_null A
      ((chain_zero F G).trans hF) ((chain_one F G).trans hG))
    exact ((Path.Homotopic.trans_refl c).map (affine _)).symm.trans z

end Pushed

theorem homotopic_iff_composite {X : Type*} [TopologicalSpace X] {x y : X} (a b : Path x y) :
    a.Homotopic b ↔ (a.trans b.symm).Homotopic (Path.refl x) := by
  constructor
  · intro h
    exact (h.hcomp (Path.Homotopic.refl b.symm)).trans (Path.Homotopic.trans_symm _)
  intro h
  exact (Path.Homotopic.trans_refl a).symm.trans
    (((Path.Homotopic.refl a).hcomp (Path.Homotopic.symm_trans b).symm).trans
      ((Path.Homotopic.trans_assoc a b.symm b).symm.trans
        ((h.hcomp (Path.Homotopic.refl b)).trans (Path.Homotopic.refl_trans b))))

theorem Pushed.independent (hm : 3 ≤ m) {a b : Path x y}
    (ha : Pushed f a) (hb : Pushed g b) (h : Relative x y f g) :
    (a.map (affine m).continuous).Homotopic (b.map (affine m).continuous) := by
  have t := (ha.trans hb.inverse).null_of_relative hm ((Relative.normalized hb.finish).mp h)
  rw [Path.map_trans,← Path.map_symm] at t
  exact (homotopic_iff_composite _ _).mpr t

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
