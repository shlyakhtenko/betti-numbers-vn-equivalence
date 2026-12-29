import Microstates.OrbitRate

namespace Microstates.OrbitTransport
open Filter MatrixTuple MicrostateProfile OrbitRate
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m n N : ℕ}

theorem refl (x : Space n N) : Conjugate x x := by
  exact ⟨1,fun i => by simp⟩

theorem packing {r δ : ℝ} (hd : 0 < δ)
    (f : Space n N → Space m N) (S : Finset (Space n N)) (hs : Separated r S)
    (hf : ∀ x ∈ S, ∀ y ∈ S, ∀ z w, Conjugate (f x) z → Conjugate (f y) w →
      dist z w < δ → ∃ a b, Conjugate x a ∧ Conjugate y b ∧ dist a b < r) :
    ∃ T : Finset (Space m N), (T : Set _) = f '' (S : Set _) ∧
      T.card = S.card ∧ Separated δ T := by
  classical
  have h (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hne : x ≠ y) (z w)
      (hz : Conjugate (f x) z) (hw : Conjugate (f y) w) : δ ≤ dist z w := by
    by_contra! hd
    obtain ⟨a,b,ha,hb,hab⟩ := hf x hx y hy z w hz hw hd
    exact hab.not_ge (hs x hx y hy hne a b ha hb)
  have hinj : Set.InjOn f (S : Set _) := by
    intro x hx y hy he
    by_contra hne
    obtain ⟨a,b,ha,hb,hab⟩ := hf x hx y hy (f x) (f y) (refl _) (refl _)
      (by rw [he,dist_self]; assumption)
    exact hab.not_ge (hs x hx y hy hne a b ha hb)
  refine ⟨S.image f,Finset.coe_image,Finset.card_image_of_injOn hinj,?_⟩
  intro x hx y hy hne
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  exact h a ha b hb (fun e => hne (congrArg f e))

variable {A B : Type*} [NormedRing A] [Algebra ℂ A] [NormedRing B] [Algebra ℂ B]
    (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A) (σ : B →ₗ[ℂ] ℂ) (Y : Fin m → B)

def Transport : Prop :=
  ∀ r > (0:ℝ), ∃ δ > (0:ℝ), ∀ t : Tolerance, ∃ s : Tolerance, ∀ᶠ N : ℕ in atTop,
    ∃ f : Space n N → Space m N,
      Set.MapsTo f (microstates τ X (Jung.cutoff X) s N) (microstates σ Y (Jung.cutoff Y) t N) ∧
      ∀ x ∈ microstates τ X (Jung.cutoff X) s N, ∀ y ∈ microstates τ X (Jung.cutoff X) s N,
        ∀ z w, Conjugate (f x) z → Conjugate (f y) w → dist z w < δ →
          ∃ a b, Conjugate x a ∧ Conjugate y b ∧ dist a b < r

theorem bounded (ht : Transport τ X σ Y) (hb : Bounded σ Y) : Bounded τ X := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨C,fun r hr => ?_⟩
  obtain ⟨δ,hd,h⟩ := ht r hr
  obtain ⟨t,ht⟩ := hC δ hd
  obtain ⟨s,hs⟩ := h t
  refine ⟨s,?_⟩
  filter_upwards [hs,ht] with N hN hB
  obtain ⟨f,hf,hsep⟩ := hN
  intro S hS h
  obtain ⟨T,he,hc,hT⟩ := packing hd f S h (fun x hx y hy => hsep x (hS hx) y (hS hy))
  rw [← hc]
  apply hB T _ hT
  rw [he]
  rintro _ ⟨x,hx,rfl⟩
  exact hf (hS hx)

end
end Microstates.OrbitTransport
