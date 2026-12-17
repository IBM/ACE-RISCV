qemu-system-riscv64 \
    --enable-kvm \
    -machine virt -nographic -m 2048 -smp 2 \
    -kernel /run/media/userdata-mmcblk0p4/git_mvle/u-boot/u-boot \
    -device virtio-blk-pci,drive=hd0 \
    -device virtio-net-pci,netdev=net0 \
    -netdev user,id=net0,net=192.168.100.1/24,dhcpstart=192.168.100.128,hostfwd=tcp::3100-:22 \
    -drive file=ubuntu-24.04.2-preinstalled-server-riscv64.img,format=raw,if=none,id=hd0
    #-device virtio-rng-pci \
    #-drive if=virtio,format=raw,file=disk.qcow \
