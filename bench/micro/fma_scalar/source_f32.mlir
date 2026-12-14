module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @fma_scalar(%out: memref<1xf32>, %x: f32, %y: f32, %z: f32, %i: index)
        kernel attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
      %result = math.fma %x, %y, %z : f32
      memref.store %result, %out[%i] : memref<1xf32>
      gpu.return
    }
  }
}
