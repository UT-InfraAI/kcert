module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @fma_scalar(%out: memref<1xf16>, %x: f16, %y: f16, %z: f16, %i: index)
        kernel attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
      %result = math.fma %x, %y, %z : f16
      memref.store %result, %out[%i] : memref<1xf16>
      gpu.return
    }
  }
}
