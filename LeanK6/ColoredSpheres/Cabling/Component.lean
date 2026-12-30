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

public import LeanK6.ColoredSpheres.Cabling.Position

@[expose] public section

set_option autoImplicit false

/-! §4.5. The normalized boundary components. The component of a partition
is the product of two spheres with fewer marks. The group of the
component is the quotient by the antidiagonal of the branch rotations at
the node, and the clutching map descends to it. -/
noncomputable section
namespace LeanK6.PeriodMaps.Harmonic
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Canonical

section Sizes
variable {m n : ℕ} (e : m+1 = n) (d : Partition n)

/-- The marks in the disk of the sphere with the distinguished marking:
the node is one of them, and the outside is the distinguished mark. -/
def big : ℕ := m+1-(strands e d).card

/-- The marks in the disk of the other sphere; the node is outside. -/
def small : ℕ := (strands e d).card

theorem split_sum : big e d+small e d = m+1 := by
  have := strands_lt e d
  unfold big small
  omega

theorem split_place : (position e d).a < big e d := by
  have := (position e d).le
  unfold big
  omega

theorem big_two : 2 ≤ big e d := by
  have := strands_lt e d
  unfold big
  omega

theorem small_two : 2 ≤ small e d := strands_two e d

theorem small_one : 1 ≤ small e d := (Nat.le_succ 1).trans (small_two e d)

theorem big_size : big e d+1 = d.val.card+1 := by
  have := strands_card e d
  unfold big
  omega

theorem small_size : small e d+1 = n-d.val.card+1 := by
  have := strands_card e d
  unfold small
  omega

end Sizes

section Group
variable (r : ℕ) {m n : ℕ} (e : m+1 = n) (d : Partition n)

/-- The two spheres of the component are joined at the node, and the disk
of the second one is moved to its marks. -/
def faceHom : Twisted (big e d) r × Twisted (small e d) r →* Twisted m r :=
  (conjDisk r (position e d).braid).comp
    (clutchHom r (split_sum e d) (split_place e d) (small_one e d))

/-- The rotations of the two branches of the node. -/
def faceNode : Node.Branches (Four.Root r) (Twisted (big e d) r) (Twisted (small e d) r) where
  a := rootHom r (geo r _ (position e d).a ((position e d).a+1))
    (geo_power (Nat.le_succ _) (split_place e d))
  b := rootHom r (geo r _ 0 (small e d)) (geo_power (Nat.zero_le _) le_rfl)
  left := rootHom_center _ (geo_power (Nat.le_succ _) (split_place e d)) (geo_center_single _ _)
  right := rootHom_center _ (geo_power (Nat.zero_le _) le_rfl) (geo_center_full _)

theorem node_first : (faceNode r e d).a (Multiplicative.ofAdd 1) =
    geo r _ (position e d).a ((position e d).a+1) :=
  rootHom_one r _ (geo_power (Nat.le_succ _) (split_place e d))

theorem node_second : (faceNode r e d).b (Multiplicative.ofAdd 1) = geo r _ 0 (small e d) :=
  rootHom_one r _ (geo_power (Nat.zero_le _) le_rfl)

theorem face_balance (t : Four.Root r) :
    faceHom r e d ((faceNode r e d).a t,1) = faceHom r e d (1,(faceNode r e d).b t) := by
  have q : ((faceHom r e d).comp (MonoidHom.inl _ _)).comp (faceNode r e d).a =
      ((faceHom r e d).comp (MonoidHom.inr _ _)).comp (faceNode r e d).b := by
    apply root_ext
    change faceHom r e d ((faceNode r e d).a (Multiplicative.ofAdd 1),1) =
      faceHom r e d (1,(faceNode r e d).b (Multiplicative.ofAdd 1))
    rw [node_first,node_second]
    change conjDisk r _ (outerHom r _ _ _ _ * innerHom r _ _ 1) =
      conjDisk r _ (outerHom r _ _ _ 1 * innerHom r _ _ _)
    rw [map_one,map_one,mul_one,one_mul,clutch_node]
  exact DFunLike.congr_fun q t

variable {r} {J : Type} [Group J] (π : Twisted m r →* J)

theorem face_relation : (faceNode r e d).relation.range ≤ (π.comp (faceHom r e d)).ker := by
  obtain ⟨L,hL,-⟩ := (faceNode r e d).descend (π.comp (faceHom r e d))
    (fun t => congrArg π (face_balance r e d t))
  intro x hx
  rw [MonoidHom.mem_ker,← hL,
    MonoidHom.mem_ker.mp (show x ∈ (faceNode r e d).clutch.ker by
      rw [Node.Branches.clutch_kernel]; exact hx),map_one]

/-- The homomorphism of the group of the component. -/
def faceIncl : (faceNode r e d).Glued →* J :=
  QuotientGroup.lift _ (π.comp (faceHom r e d)) (face_relation e d π)

theorem faceIncl_clutch (x : Twisted (big e d) r × Twisted (small e d) r) :
    faceIncl e d π ((faceNode r e d).clutch x) = π (faceHom r e d x) := rfl

theorem face_left (x : Twisted (big e d) r) : faceHom r e d (x,1) =
    conjDisk r (position e d).braid (outerHom r (split_sum e d) (split_place e d) (small_one e d) x) :=
  congrArg (conjDisk r (position e d).braid)
    (DFunLike.congr_fun (clutch_inl (split_sum e d) (split_place e d) (small_one e d)) x)

theorem face_right (x : Twisted (small e d) r) : faceHom r e d (1,x) =
    conjDisk r (position e d).braid (innerHom r (split_sum e d) (split_place e d) x) :=
  congrArg (conjDisk r (position e d).braid)
    (DFunLike.congr_fun (clutch_inr (split_sum e d) (split_place e d) (small_one e d)) x)

end Group

section Map
variable {h : Theory} {r : ℕ} (M : TwistedSpheres h r) {m n : ℕ} (e : m+1 = n) (d : Partition n)
  (hm : 2 ≤ m)

theorem exists_component :
    ∃ (f : M.X (big e d) × M.X (small e d) → M.X m)
      (q : ∀ (g : Twisted (big e d) r × Twisted (small e d) r)
        (x : M.X (big e d) × M.X (small e d)), f (g.1 • x.1,g.2 • x.2) = faceHom r e d g • f x),
      h.Alg (h.prod (M.str _ (big_two e d)) (M.str _ (small_two e d))) (M.str m hm)
        ⟨faceHom r e d,f,q⟩ ∧
      ((position e d).braid = 1 → ∀ x, f x = M.glue (split_sum e d) (split_place e d) x.1 x.2) := by
  have base := M.glue_alg (split_sum e d) (split_place e d) (big_two e d) (small_two e d) hm
  by_cases hc : (position e d).braid = 1
  · have key : ∀ u : Twisted (big e d) r × Twisted (small e d) r →* Twisted m r,
        u = clutchHom r (split_sum e d) (split_place e d) (small_one e d) →
        ∃ q : ∀ (g : Twisted (big e d) r × Twisted (small e d) r)
          (x : M.X (big e d) × M.X (small e d)),
          M.glue (split_sum e d) (split_place e d) (g.1 • x.1) (g.2 • x.2) =
            u g • M.glue (split_sum e d) (split_place e d) x.1 x.2,
        h.Alg (h.prod (M.str _ (big_two e d)) (M.str _ (small_two e d))) (M.str m hm)
          ⟨u,fun x => M.glue (split_sum e d) (split_place e d) x.1 x.2,q⟩ := by
      rintro _ rfl
      exact ⟨_,base⟩
    obtain ⟨q,hq⟩ := key (faceHom r e d) (by rw [faceHom,hc,conjDisk_one]; rfl)
    exact ⟨_,q,hq,fun _ _ => rfl⟩
  · exact ⟨_,_,h.comp base (M.move_alg (position e d).braid hm),fun h => absurd h hc⟩

/-- The normalization of the component of a partition, on the covers. -/
def faceMap : Cover.Map ((M.cover (big e d)).prod (M.cover (small e d))) (M.cover m) :=
  ⟨faceHom r e d,(exists_component M e d hm).choose,(exists_component M e d hm).choose_spec.choose⟩

theorem face_alg : h.Alg (h.prod (M.str _ (big_two e d)) (M.str _ (small_two e d))) (M.str m hm)
    (faceMap M e d hm) := (exists_component M e d hm).choose_spec.choose_spec.1

theorem face_glue (hc : (position e d).braid = 1) (x : M.X (big e d)) (y : M.X (small e d)) :
    (faceMap M e d hm).map (x,y) = M.glue (split_sum e d) (split_place e d) x y :=
  (exists_component M e d hm).choose_spec.choose_spec.2 hc (x,y)

theorem face_straight (hc : (position e d).braid = 1) :
    faceHom r e d = clutchHom r (split_sum e d) (split_place e d) (small_one e d) := by
  rw [faceHom,hc,conjDisk_one]
  rfl

end Map

end LeanK6.PeriodMaps.Harmonic
end
